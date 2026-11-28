#!/usr/bin/env python3
"""After a failed build of a pruned tree: put the declarations the errors ask for on the keep list.

    python3 prune_fix.py <build.log> [--report kit/prune/report.json] [--keep kit/prune/keep.txt]

A removed declaration that was still needed shows up as "Unknown identifier `x`", "Unknown
constant `X`", "does not contain `X`" or "Invalid field `x`". Every removed declaration whose full
name or last component matches is added to keep.txt (it then counts as a root, so what it uses
is kept too). Exit 0: something added. Exit 1: nothing matched (send the errors to Claude).
"""
import argparse, json, pathlib, re, sys

here = pathlib.Path(__file__).resolve().parent.parent
ap = argparse.ArgumentParser()
ap.add_argument("log", type=pathlib.Path)
ap.add_argument("--report", type=pathlib.Path, default=here / "prune" / "report.json")
ap.add_argument("--keep", type=pathlib.Path, default=here / "prune" / "keep.txt")
a = ap.parse_args()

dead = json.loads(a.report.read_text())["dead"]
by_leaf = {}
for n in dead:
    by_leaf.setdefault(n.split(".")[-1], []).append(n)
have = set()
if a.keep.exists():
    have = {l.split("#")[0].strip() for l in a.keep.read_text().splitlines()} - {""}

log = a.log.read_text(errors="replace")
names = set(re.findall(r"(?:Unknown identifier|Unknown constant|does not contain|Invalid field)\s+`([^`]+)`", log))
names |= set(re.findall(r"unknown (?:identifier|constant) '([^']+)'", log))
add = {}
for t in names:
    for cand in {t, t.split(".")[-1]}:
        for n in by_leaf.get(cand.split(".")[-1], []):
            if (n == t or n.endswith("." + t) or n.split(".")[-1] == cand) and n not in have:
                add.setdefault(n, t)
if not add:
    print("no removed declaration matches these errors"); sys.exit(1)
a.keep.parent.mkdir(parents=True, exist_ok=True)
with a.keep.open("a") as fh:
    for n, t in add.items():
        fh.write(f"{n}  # error named `{t}`\n")
print(f"keeping {len(add)} more:", *add, sep="\n  ")
