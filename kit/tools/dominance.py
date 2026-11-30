#!/usr/bin/env python3
"""P1 / level 3: which declarations, if proved differently, would delete the most tokens.

    python3 dominance.py <project> [--top 60] [--out kit/p1/dominance.md]

Use graph from .ilean (every usage records the declaration it occurs in). A virtual root points
to the five Main theorems and to everything Lean may use without naming it (instances, classes,
structures, anything with an attribute, constants mentioned outside declarations). In the
dominator tree of that graph, the subtree of d is everything reachable from the root only through
d: replace d's proof by another argument (or a Mathlib lemma, or a narrower statement) and that
whole subtree can go. Its size in tokens is d's exclusive mass.

Reported per declaration: exclusive mass (tokens, % of total), own tokens, kind, module, whether
its docstring says "Known result", the declarations outside its subtree that use it (its
consumers: what a replacement must still provide), and the docstring's first line.
Needs a finished build of the current tree (its .ilean files).
"""
import argparse, collections, json, pathlib, re, sys

import networkx as nx

ap = argparse.ArgumentParser()
ap.add_argument("project", type=pathlib.Path)
ap.add_argument("--top", type=int, default=60)
ap.add_argument("--out", type=pathlib.Path,
                default=pathlib.Path(__file__).resolve().parent.parent / "p1" / "dominance.md")
a = ap.parse_args()

P = a.project.resolve()
m = re.search(r'^srcDir\s*=\s*"([^"]+)"', (P / "lakefile.toml").read_text(), re.M) \
    if (P / "lakefile.toml").exists() else None
SRC = P / (m.group(1) if m else ".")
ILEAN = P / ".lake" / "build" / "lib" / "lean"
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from score import TOKEN, strip_comments  # noqa: E402

mods = {}
for f in sorted(SRC.rglob("*.lean")):
    if ".lake" in f.relative_to(P).parts:
        continue
    mods[".".join(f.relative_to(SRC).with_suffix("").parts)] = f
lines = {mod: f.read_text().split("\n") for mod, f in mods.items()}

defs, edges, loose = {}, collections.defaultdict(set), set()
for mod in mods:
    il = ILEAN / pathlib.Path(*mod.split(".")).with_suffix(".ilean")
    if not il.exists():
        sys.exit(f"missing {il}: build first")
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
                loose.add(name)

KIND = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|nonrec|partial|scoped|local)\s+)*"
                  r"(theorem|lemma|def|abbrev|instance|structure|class|inductive|opaque|axiom)\b")
TOP = re.compile(r"^(?:/--|/-!|@\[|[A-Za-z#])")


def decl_info(mod, line):
    L = lines[mod]
    km = KIND.match(L[line])
    if not km:
        return None
    attr = "@[" in L[line].split(km.group(1))[0]
    k, doc = line - 1, ""
    while k >= 0 and L[k].startswith("@["):
        attr = True; k -= 1
    if k >= 0 and L[k].rstrip().endswith("-/"):
        j = k
        while j >= 0 and not L[j].lstrip().startswith("/-"):
            j -= 1
        if j >= 0 and L[j].lstrip().startswith("/--"):
            doc = " ".join(x.strip() for x in L[j:k + 1]).replace("/--", "").replace("-/", "").strip()
    end = line + 1
    while end < len(L) and not (L[end] and TOP.match(L[end])):
        end += 1
    tok = len(TOKEN.findall(strip_comments("\n".join(L[line:end]))))
    return km.group(1), attr, tok, doc


info = {}
for name, (mod, line) in defs.items():
    d = decl_info(mod, line)
    if d:
        info[name] = (mod,) + d

# map generated / auxiliary parents (x.proof_1, x.match_1, …) to their written declaration
def owner(n):
    b = n
    while b not in info and "." in b:
        b = b.rsplit(".", 1)[0]
    return b if b in info else None


G = nx.DiGraph()
ROOT = "⟨root⟩"
G.add_node(ROOT)
for n in info:
    G.add_node(n)
for parent, used in edges.items():
    p = owner(parent)
    for u in used:
        q = owner(u)
        if q and q != p:
            G.add_edge(p if p else ROOT, q)
for n, (mod, kind, attr, tok, doc) in info.items():
    if mod in ("Main",) or attr or kind not in ("theorem", "lemma", "def", "abbrev"):
        G.add_edge(ROOT, n)
for n in loose:
    q = owner(n)
    if q:
        G.add_edge(ROOT, q)

idom = nx.immediate_dominators(G, ROOT)
kids = collections.defaultdict(list)
for n, d in idom.items():
    if n != d:
        kids[d].append(n)
mass = {}
order = list(nx.dfs_postorder_nodes(nx.DiGraph([(d, n) for n, d in idom.items() if n != d]), ROOT))
for n in order:
    mass[n] = (info[n][3] if n in info else 0) + sum(mass[c] for c in kids[n])
total = mass[ROOT]
unreached = [n for n in info if n not in idom]


def subtree(n):
    out, st = {n}, [n]
    while st:
        x = st.pop()
        for c in kids[x]:
            out.add(c); st.append(c)
    return out


rows = []
for n in info:
    if n not in mass or n == ROOT:
        continue
    mod, kind, attr, tok, doc = info[n]
    rows.append((mass[n], n))
rows.sort(reverse=True)


def describe(n):
    mod, kind, attr, tok, doc = info[n]
    S = subtree(n)
    consumers = sorted({p for p in G.predecessors(n) if p not in S})
    return dict(name=n, module=mod, kind=kind, own=tok, mass=mass[n], pct=100 * mass[n] / total,
                known="Known result" in doc, doc=doc[:160], consumers=consumers[:8],
                n_consumers=len(consumers), size=len(S))


top_all = [describe(n) for _, n in rows[:a.top]]
known = [describe(n) for _, n in rows if "Known result" in info[n][4]][:a.top]
a.out.parent.mkdir(parents=True, exist_ok=True)
with a.out.open("w") as fh:
    fh.write(f"# Exclusive token mass (dominator tree of the .ilean use graph)\n\n"
             f"total {total} tokens in {len(info)} declarations; not reached from the root: {len(unreached)}\n\n")
    for title, rs in (("Known results, by exclusive mass", known), ("All declarations, by exclusive mass", top_all)):
        fh.write(f"## {title}\n\n| mass | % | own | decls | kind | declaration | consumers | doc |\n|---|---|---|---|---|---|---|---|\n")
        for r in rs:
            fh.write(f"| {r['mass']} | {r['pct']:.2f} | {r['own']} | {r['size']} | {r['kind']} | `{r['name']}` ({r['module']}) | "
                     f"{r['n_consumers']}: {', '.join('`' + c + '`' for c in r['consumers'][:4])} | {r['doc'][:90]} |\n")
        fh.write("\n")
(a.out.with_suffix(".json")).write_text(json.dumps(dict(total=total, known=known, top=top_all), indent=1, ensure_ascii=False))
print(f"total {total} tokens, {len(info)} declarations")
print("Known results by exclusive mass:")
for r in known[:25]:
    print(f"  {r['mass']:7d} {r['pct']:5.2f}%  {r['name'][:60]:60} consumers {r['n_consumers']}")
print(f"report: {a.out} (+ .json)")
