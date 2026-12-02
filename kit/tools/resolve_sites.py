#!/usr/bin/env python3
"""Resolve the `.leaf` uses that .ilean does not record, with Lean itself.

For every duplicate leaf, dedup_rename.py finds `.leaf` occurrences that the reference index has
no entry for (leading-dot `.map`, `x.map` field notation inside postponed elaboration, ...). It
used to block such renames, and the fix loop then guessed from error text. This script elaborates
each module that holds such a site (kit/tools/ResolveSites.lean, against the existing build) and
records which constant each occurrence resolved to.

Output: kit/dedup/sites.tsv   module  line  end_col(codepoints)  leaf  constant
Run on the tree that the current .olean/.ilean files were built from (before applying renames).
Usage: resolve_sites.py <project> [--jobs N] [--kinds ...]
"""
import argparse, concurrent.futures as cf, contextlib, io, os, pathlib, subprocess, sys, time
ap = argparse.ArgumentParser()
ap.add_argument("project"); ap.add_argument("--jobs", type=int, default=max(1, (os.cpu_count() or 2)))
ap.add_argument("--kinds", default="theorem,lemma,def,abbrev,instance,structure,class")
ap.add_argument("--out", default=None)
a = ap.parse_args()
KIT = pathlib.Path(__file__).resolve().parent.parent
proj = pathlib.Path(a.project).resolve()
# reuse dedup_rename.py's loading and site detection (everything before its planning step)
src = (KIT / "tools/dedup_rename.py").read_text().split("\nunindexed_cache = {}")[0]
g = {"__name__": "resolve_sites"}
sys.argv = ["dedup_rename.py", str(proj), "--kinds", a.kinds]
with contextlib.redirect_stdout(io.StringIO()):
    exec(compile(src, "dedup_rename.py", "exec"), g)
by_mod = {}
for lf in g["dups"]:
    for m_, k in g["unindexed_dot_uses"](lf):
        by_mod.setdefault(m_, set()).add(lf)
out = pathlib.Path(a.out or KIT / "dedup/sites.tsv")
done = set()
if out.exists():
    done = {l.split("\t")[0] for l in out.read_text().splitlines() if l}
todo = [(m_, sorted(ls)) for m_, ls in sorted(by_mod.items()) if m_ not in done]
print(f"{sum(len(v) for v in by_mod.values())} (module, leaf) pairs in {len(by_mod)} modules; "
      f"{len(todo)} to elaborate, {a.jobs} at a time", flush=True)
env = dict(os.environ, PATH=os.path.expanduser("~/.elan/bin") + ":" + os.environ["PATH"])


def run(item):
    m_, ls = item
    f = g["mods"][m_]
    t = time.time()
    p = subprocess.run(["lake", "env", "lean", "--tstack=400000", "--run",
                        str(KIT / "tools/ResolveSites.lean"), str(f), ",".join(ls)],
                       cwd=proj, capture_output=True, text=True, env=env)
    errs = [l for l in p.stderr.splitlines() if l.startswith("ERR")]
    rows = [f"{m_}\t" + l.replace(":", "\t", 1) for l in p.stdout.splitlines() if l.strip()]
    return m_, rows, errs, p.returncode, time.time() - t


with cf.ThreadPoolExecutor(a.jobs) as ex, open(out, "a") as fo:
    for i, (m_, rows, errs, rc, dt) in enumerate(ex.map(run, todo), 1):
        if rc == 0 and not errs:
            fo.write("".join(r + "\n" for r in rows) or f"{m_}\t0\t0\t-\t-\n"); fo.flush()
        print(f"[{i}/{len(todo)}] {m_}: {len(rows)} resolved, rc={rc}, {len(errs)} errors, {dt:.0f}s"
              + ("".join("\n    " + e for e in errs[:3])), flush=True)
