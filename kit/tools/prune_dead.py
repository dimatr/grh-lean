#!/usr/bin/env python3
"""P1: find and remove declarations the five Main theorems never use.

    python3 prune_dead.py <project> --base <git-ref> [--keep kit/prune/keep.txt] [--apply]

Use graph from .ilean: every usage records the declaration it occurs in, so edges are
  (declaration containing the usage) -> (constant used).
Live = reachable from the roots:
  - every declaration in Main / Statements;
  - declarations Lean or tactics may use WITHOUT naming them: anything with an attribute
    (@[simp], @[ext], @[grind], @[instance], …), every instance / class / structure /
    inductive / opaque, and every constant mentioned outside a declaration (attribute, notation,
    macro, export lines);
  - usages whose containing declaration is not a written declaration (generated, macro, syntax);
  - names listed in --keep (one per line; grown by prune_fix.py after a failed build).
Dead = written theorem/lemma/def/abbrev that is not live. Its span (doc comment and attributes
above it, up to the next top-level command) is removed.

--base: the git ref of the tree the .ilean files were built from (the commit before pruning).
--apply always starts from that ref, so rounds never accumulate damage.
"""
import argparse, collections, json, pathlib, re, subprocess, sys

ap = argparse.ArgumentParser()
ap.add_argument("project", type=pathlib.Path)
ap.add_argument("--base", required=True, help="git ref of the unpruned tree the build came from")
ap.add_argument("--keep", type=pathlib.Path,
                default=pathlib.Path(__file__).resolve().parent.parent / "prune" / "keep.txt")
ap.add_argument("--apply", action="store_true")
ap.add_argument("--report", type=pathlib.Path)
a = ap.parse_args()

P = a.project.resolve()
m = re.search(r'^srcDir\s*=\s*"([^"]+)"', (P / "lakefile.toml").read_text(), re.M) \
    if (P / "lakefile.toml").exists() else None
SRC = P / (m.group(1) if m else ".")
ILEAN = P / ".lake" / "build" / "lib" / "lean"
REPO = pathlib.Path(subprocess.run(["git", "-C", str(P), "rev-parse", "--show-toplevel"],
                                   capture_output=True, text=True, check=True).stdout.strip())
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from score import TOKEN, strip_comments  # noqa: E402


def base_text(path: pathlib.Path) -> str:
    rel = path.resolve().relative_to(REPO).as_posix()
    return subprocess.run(["git", "-C", str(REPO), "show", f"{a.base}:{rel}"],
                          capture_output=True, text=True, check=True).stdout


mods = {}
for f in sorted(SRC.rglob("*.lean")):
    if ".lake" in f.relative_to(P).parts:
        continue
    mods[".".join(f.relative_to(SRC).with_suffix("").parts)] = f
text = {mod: base_text(f) for mod, f in mods.items()}
lines = {mod: t.split("\n") for mod, t in text.items()}

# ---- use graph ---------------------------------------------------------------------------------
defs, edges, loose = {}, collections.defaultdict(set), set()
for mod in mods:
    il = ILEAN / pathlib.Path(*mod.split(".")).with_suffix(".ilean")
    if not il.exists():
        sys.exit(f"missing {il}: build the --base tree first")
    for key, v in json.loads(il.read_text())["references"].items():
        k = json.loads(key)
        if "c" not in k:
            continue
        name = k["c"]["n"]
        if v.get("definition") and k["c"]["m"] == mod:
            defs[name] = (mod, v["definition"][0])
        for u in v.get("usages", []):
            if len(u) > 4 and u[4]:
                edges[u[4]].add(name)
            else:
                loose.add(name)          # used outside any declaration: attribute/notation/export

KIND = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|nonrec|partial|scoped|local)\s+)*"
                  r"(theorem|lemma|def|abbrev|instance|structure|class|inductive|opaque|axiom)\b")
TOP = re.compile(r"^(?:/--|/-!|@\[|[A-Za-z#])")


def decl_info(mod, line):
    """kind, has_attribute, (start_line, end_line) of the top-level command declaring at `line`"""
    L = lines[mod]
    s0 = line                      # the declaring keyword must be on the name's line
    km = KIND.match(L[s0])
    if not km:
        return None
    start, attr = s0, "@[" in L[s0].split(km.group(1))[0]
    k = s0 - 1
    while k >= 0 and (L[k].startswith("@[") or L[k].startswith("  ") and L[k].rstrip().endswith("]")
                      and any(L[j].startswith("@[") for j in range(max(0, k - 3), k))):
        attr = True; start = k; k -= 1
    if k >= 0 and L[k].rstrip().endswith("-/"):          # doc comment directly above
        j = k
        while j >= 0 and not L[j].lstrip().startswith("/-"):
            j -= 1
        if j >= 0 and L[j].lstrip().startswith("/--"):
            start = j
    end = s0 + 1
    while end < len(L) and not (L[end] and TOP.match(L[end])):
        end += 1
    while end > s0 + 1 and not L[end - 1].strip():
        end -= 1
    return km.group(1), attr, (start, end)


info = {}
for name, (mod, line) in defs.items():
    d = decl_info(mod, line)
    if d:
        info[name] = (mod,) + d

keep = set()
if a.keep.exists():
    keep = {l.split("#")[0].strip() for l in a.keep.read_text().splitlines()} - {""}

roots = set(loose) | {n for n in keep}
for n, (mod, kind, attr, _) in info.items():
    if mod in ("Main", "Statements") or attr or kind not in ("theorem", "lemma", "def", "abbrev"):
        roots.add(n)
for parent in edges:
    if parent not in info:
        base = parent
        while "." in base and base not in info:
            base = base.rsplit(".", 1)[0]
        if base not in info:
            roots.add(parent)          # generated / macro / syntax parent: keep what it uses
live, stack = set(), list(roots)
while stack:
    x = stack.pop()
    if x in live:
        continue
    live.add(x)
    stack.extend(edges.get(x, ()))
    for y in list(edges):              # usages inside generated children (x.proof_1, x.match_1…)
        if y.startswith(x + ".") and y not in info and y not in live:
            stack.append(y)

dead = sorted(n for n in info if n not in live)
spans = collections.defaultdict(list)
for n in dead:
    mod, kind, attr, (s, e) = info[n]
    spans[mod].append((s, e, n))


def toks(s: str) -> int:
    return len(TOKEN.findall(strip_comments(s)))


total = sum(toks("\n".join(l for l in t.split("\n") if not l.startswith("import ")))
            for mod, t in text.items() if mod != "Statements")
dead_tok = sum(toks("\n".join(lines[mod][s:e])) for mod, ss in spans.items() for s, e, _ in ss)
kinds = collections.Counter(info[n][1] for n in dead)
print(f"declarations {len(info)}, live {len(info) - len(dead)}, dead {len(dead)} {dict(kinds)}")
print(f"dead tokens {dead_tok} of {total} = {100 * dead_tok / total:.2f}%  "
      f"(S_tok +{50 * dead_tok / total:.2f}, total score +{20 * dead_tok / total:.2f})")
if a.report:
    a.report.parent.mkdir(parents=True, exist_ok=True)
    a.report.write_text(json.dumps(dict(dead=dead, dead_tokens=dead_tok, total_tokens=total), indent=1))
if not a.apply:
    for n in dead[:20]:
        print("  dead:", n)
    print("(dry run; --apply to remove)"); sys.exit(0)

for mod, f in mods.items():
    L = lines[mod][:]
    for s, e, _ in sorted(spans.get(mod, []), reverse=True):
        del L[s:e]
    f.write_text("\n".join(L))
print(f"removed {len(dead)} declarations from {len(spans)} files (from {a.base})")
