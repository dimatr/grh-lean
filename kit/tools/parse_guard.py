#!/usr/bin/env python3
"""Layout guard for renames: Lean's parser is column-sensitive (a `by` block's continuation lines
must stay right of where its tactics start). A longer name earlier on the line pushes that column
right and can end the block early -> parse errors in a file whose text is otherwise fine.

Parses every src file that differs from <base> (old and new version) with ParseCheck.lean against
one imported environment (declarations are not elaborated, ~2 min), keeps only parse errors that
the old version did not have, undoes the nearest rename above each (dedup_fix.py --revert) and
repeats until the tree parses clean.  Usage: parse_guard.py <project> [--base HEAD]
"""
import argparse, json, pathlib, re, subprocess, sys, tempfile, os
ap = argparse.ArgumentParser()
ap.add_argument("project", type=pathlib.Path); ap.add_argument("--base", default="HEAD")
ap.add_argument("--root", default="Main", help="module whose environment supplies the syntax")
a = ap.parse_args()
KIT = pathlib.Path(__file__).resolve().parent.parent
proj = a.project.resolve(); repo = KIT.parent
env = dict(os.environ, PATH=os.path.expanduser("~/.elan/bin") + ":" + os.environ["PATH"])
DECL = re.compile(r"^(?:@\[|(?:private |protected |noncomputable |nonrec )*(?:theorem|lemma|def|abbrev|"
                  r"instance|structure|class|inductive|example|opaque)\b)")
IDC = r"[\w'!?₀-₉]"


def parse_errors():
    rel = subprocess.run(["git", "-C", str(repo), "diff", "--name-only", a.base, "--", str(proj / "src")],
                         capture_output=True, text=True, check=True).stdout.split()
    rel = [r for r in rel if r.endswith(".lean") and (repo / r).exists()]
    tmp = pathlib.Path(tempfile.mkdtemp())
    paths = []
    for r in rel:
        old = subprocess.run(["git", "-C", str(repo), "show", f"{a.base}:{r}"], capture_output=True, text=True)
        if old.returncode == 0:
            p = tmp / ("old__" + r.replace("/", "__")); p.write_text(old.stdout); paths.append(str(p))
        paths.append(str(repo / r))
    print(f"parse-checking {len(rel)} changed files ...", flush=True)
    out = subprocess.run(["lake", "env", "lean", "--tstack=400000", "--run", str(KIT / "tools/ParseCheck.lean"), a.root],
                         input="\n".join(paths) + "\n", capture_output=True, text=True, cwd=proj, env=env).stdout
    errs = {}
    for l in out.splitlines():
        f, pos, *msg = l.split("\t")
        if pos != "DONE":
            errs.setdefault(f, []).append((int(pos.split(":")[0]), msg[0] if msg else ""))
    new = []
    for r in rel:
        oldset = {m for _, m in errs.get(str(tmp / ("old__" + r.replace("/", "__"))), [])}
        new += [(repo / r, ln, m) for ln, m in errs.get(str(repo / r), []) if m not in oldset]
    return new


rep = json.loads((KIT / "dedup/report.json").read_text())["renames"]
revf = KIT / "dedup/reverted.txt"
for rnd in range(1, 6):
    errs = parse_errors()
    if not errs:
        print("parse guard: clean"); sys.exit(0)
    done = {l.split("#")[0].strip() for l in revf.read_text().splitlines()} if revf.exists() else set()
    live = {n.split(".")[-1]: o for o, n in rep.items() if o not in done}
    undo = set()
    for f, ln, m in errs:
        L = f.read_text().split("\n"); s = ln - 1
        while s > 0 and not DECL.match(L[s]):
            s -= 1
        pick = None
        for i in range(ln - 1, s - 1, -1):          # nearest renamed name above the error
            for nl, o in live.items():
                if re.search(rf"(?<!{IDC}){re.escape(nl)}(?!{IDC})", L[i]):
                    pick = o; break
            if pick: break
        print(f"  {f.relative_to(proj)}:{ln} {m[:70]}  -> undo {pick}")
        if pick: undo.add(pick)
    if not undo:
        print("parse errors not caused by a live rename; send them to Claude"); sys.exit(1)
    subprocess.run([sys.executable, str(KIT / "tools/dedup_fix.py"), "/dev/null", str(proj), "--revert", *sorted(undo)], check=True)
sys.exit(1)
