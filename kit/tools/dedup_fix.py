#!/usr/bin/env python3
"""P4 repair: undo the renames that a failed build points at.

    python3 dedup_fix.py <build.log> <project> [--report kit/dedup/report.json]
                         [--reverted kit/dedup/reverted.txt] [--revert OLD.NAME ...]

Every new name chosen by dedup_rename.py is unique in the project, so undoing a rename is a
whole-identifier text replacement new leaf -> old leaf over src/ (companions like
new.eq_1 follow automatically). Which renames to undo is read from the error messages:
  - a constant/field named in "Unknown constant", "Unknown identifier", "does not contain",
    "Invalid field", "overloaded" messages: renames whose OLD leaf equals that name's leaf
    (also with a generated suffix _iff/_apply/_assoc/_def removed), e.g. `Hall.ext_iff` -> Hall.ext;
    `Exists.refl` (expected type guessed) -> every renamed `…refl`;
  - any NEW leaf that appears in such a message, e.g. `S.filling_IsNear γ` -> undo filling_IsNear.
  - fallback, for errors whose message names no renamed constant (tactic failures, macros,
    field notation through a renamed type): undo the renames used inside the enclosing declaration,
    renames whose new name is printed in the message/goal, and renames whose OLD leaf is still
    written as `.leaf` on the error line or the line above (a usage .ilean did not record).
Over-undoing is harmless (one duplicate name more); under-undoing costs another round.
Exit 0: undid something. Exit 1: nothing new to undo (send the errors to Claude).
"""
import argparse, json, pathlib, re, sys

ap = argparse.ArgumentParser()
ap.add_argument("log", type=pathlib.Path)
ap.add_argument("project", type=pathlib.Path)
here = pathlib.Path(__file__).resolve().parent.parent
ap.add_argument("--report", type=pathlib.Path, default=here / "dedup" / "report.json")
ap.add_argument("--reverted", type=pathlib.Path, default=here / "dedup" / "reverted.txt")
ap.add_argument("--revert", nargs="*", default=[], help="old full names to undo explicitly")
a = ap.parse_args()

renames = json.loads(a.report.read_text())["renames"]          # old full -> new full
done = set()
if a.reverted.exists():
    done = {l.split("#")[0].strip() for l in a.reverted.read_text().splitlines()} - {""}
live = {o: n for o, n in renames.items() if o not in done}
resweep = {o: n for o, n in renames.items() if o in done}
leaf = lambda s: s.split(".")[-1]
by_old_leaf = {}
for o in live:
    by_old_leaf.setdefault(leaf(o), []).append(o)
# Lean identifier characters: letters (incl. Greek, letter-like symbols), digits, _ ' ! ? and the
# subscripts Lean accepts; NOT modifier letters / superscripts such as ˣ ᵀ ᴴ ⁻ ¹ (those are notation:
# `D.Eˣ` is Units of D.E). Python's \w would count ˣ as a letter.
_SUB = "\u2080-\u209C\u1D62-\u1D6A\u2C7C"
_NOT = "\u02B0-\u02FF\u1D2C-\u1D61\u1D6B-\u1DBF\u2070-\u207F\u00B2\u00B3\u00B9"
IDC = rf"(?:[{_SUB}]|(?![{_NOT}])[\w'!?])"

# ---- error messages ----------------------------------------------------------------------------
HEAD = re.compile(r"error:?\s*(?:\./)*([^:\s]+\.lean):(\d+):(\d+):(.*)$")
msgs, cur = [], None
for l in a.log.read_text(errors="replace").splitlines():
    m = HEAD.search(l)
    if m:
        cur = [m.group(4)]; msgs.append((m.group(1), int(m.group(2)), int(m.group(3)), cur)); continue
    if cur is not None and re.match(r"^\s*(error|warning|info|✖|⚠|✔|ℹ|Build|Some required)", l):
        cur = None
    elif cur is not None:
        cur.append(l)
# repair first: re-apply every earlier undo of this pass with the Lean identifier boundary
# (a \w boundary once left `D.data_Eˣ` behind). Errors in files it changed are not used to
# pick further undos this round: the rebuild decides whether they are gone.
_m = re.search(r'^srcDir\s*=\s*"([^"]+)"', (a.project / "lakefile.toml").read_text(), re.M) \
    if (a.project / "lakefile.toml").exists() else None
src0 = a.project / (_m.group(1) if _m else ".")
fixed_files = set()
if resweep:
    rx0 = [(re.compile(rf"(?<!{IDC}){re.escape(leaf(n))}(?!{IDC})"), leaf(o)) for o, n in resweep.items()]
    for p in src0.rglob("*.lean"):
        if ".lake" in p.relative_to(a.project).parts:
            continue
        t = p.read_text(); u = t
        for rx, old in rx0:
            u = rx.sub(old, u)
        if u != t:
            p.write_text(u); fixed_files.add(p.resolve())
    if fixed_files:
        print(f"re-applied earlier undos in {len(fixed_files)} files (leftovers next to notation like ˣ)")
fixed = len(fixed_files)
_in_fixed = lambda f: any(str(x).endswith("/" + f.split("/", 1)[-1]) or str(x).endswith(f) for x in fixed_files)
msgs = [m for m in msgs if not _in_fixed(m[0])]

RELEVANT = re.compile(r"Unknown constant|Unknown identifier|does not contain|Invalid field|overloaded")

pick = {}
explained = set()
for f, line, col, body in msgs:
    text = "\n".join(body)
    if not RELEVANT.search(text):
        continue
    names = set(re.findall(r"`([^`\s]+)`", text)) | set(re.findall(r"Unknown constant `?([\w.'!?]+)", text))
    before = len(pick)
    stems_of = {t: {t, re.sub(r"_(iff|apply|assoc|def|symm_apply)$", "", t)} for t in names}
    # exact first: a rename whose old full name is the named constant (or its generator)
    exact = {t: [o for o in live if any(o == x or o.endswith("." + x) for x in st if "." in x)]
             for t, st in stems_of.items()}
    for t, os_ in exact.items():
        for o in os_:
            pick.setdefault(o, f"{f}:{line} `{t}`")
    # namespace only guessed by Lean (e.g. `Exists.refl` from the expected type): match the leaf,
    # but only when the message named no renamed constant exactly (else the siblings are innocent)
    if not any(exact.values()):
        for t in names:
            lf = leaf(t)
            for cand in {lf, re.sub(r"_(iff|apply|assoc|def|symm_apply)$", "", lf)}:
                for o in by_old_leaf.get(cand, []):
                    pick.setdefault(o, f"{f}:{line} `{t}` (leaf)")
    for o, n in live.items():
        if re.search(rf"(?<!{IDC}){re.escape(leaf(n))}(?!{IDC})", text):
            pick.setdefault(o, f"{f}:{line} new name `{leaf(n)}` in message")
    if len(pick) > before:          # this error pointed at a rename: it is explained
        explained.add((f, line, col))
# fallback: an error whose message names no renamed constant (tactic failure, macro, field
# notation through a renamed type) -> undo the renames used inside its enclosing declaration
mm = re.search(r'^srcDir\s*=\s*"([^"]+)"', (a.project / "lakefile.toml").read_text(), re.M) \
    if (a.project / "lakefile.toml").exists() else None
SRC_DIR = mm.group(1) if mm else "."
DECL_START = re.compile(r"^(?:@\[|(?:private |protected |noncomputable |nonrec |scoped |local )*"
                        r"(?:theorem|lemma|def|abbrev|instance|structure|class|inductive|example|opaque)\b)")
new_rx = {o: re.compile(rf"(?<!{IDC}){re.escape(leaf(n))}(?!{IDC})") for o, n in live.items()}
for f, line, col, body in msgs:
    if (f, line, col) in explained:
        continue
    text = "\n".join(body)
    for o, rx in new_rx.items():       # new name shown in the message, e.g. in the printed goal
        if rx.search(text):
            pick.setdefault(o, f"{f}:{line} new name in message/goal")
    p = a.project / f
    if not p.exists():
        p = a.project / SRC_DIR / pathlib.Path(f).relative_to(pathlib.Path(f).parts[0])
    if not p.exists():
        continue
    L = p.read_text().split("\n")
    s0 = line - 1
    while s0 > 0 and not DECL_START.match(L[s0]):
        s0 -= 1
    e0 = line
    while e0 < len(L) and not DECL_START.match(L[e0]):
        e0 += 1
    chunk = "\n".join(L[s0:e0])
    for o, rx in new_rx.items():
        if rx.search(chunk):
            pick.setdefault(o, f"{f}:{line} used in the failing declaration")
    # a `.leaf` shorthand left with its OLD name (usage .ilean did not record, e.g. inside a
    # `·` function): look at the error line and the line above it
    near = "\n".join(L[max(0, line - 2):line])
    for tok in re.findall(rf"(?<!{IDC})\.([^\W\d][\w'!?]*)", near):
        for o in by_old_leaf.get(tok, []):
            pick.setdefault(o, f"{f}:{line} `.{tok}` still uses the old name")
for o in a.revert:
    if o in live:
        pick.setdefault(o, "explicit")

if not pick:
    if fixed:
        sys.exit(0)
    print("nothing to undo from these errors"); sys.exit(1)

# ---- undo: whole-identifier replacement new leaf -> old leaf ----------------------------------
m = re.search(r'^srcDir\s*=\s*"([^"]+)"', (a.project / "lakefile.toml").read_text(), re.M) \
    if (a.project / "lakefile.toml").exists() else None
src = a.project / (m.group(1) if m else ".")
pats = [(re.compile(rf"(?<!{IDC}){re.escape(leaf(live[o]))}(?!{IDC})"), leaf(o)) for o in pick]
changed = 0
for p in src.rglob("*.lean"):
    if ".lake" in p.relative_to(a.project).parts:
        continue
    t = p.read_text(); u = t
    for rx, old in pats:
        u = rx.sub(old, u)
    if u != t:
        p.write_text(u); changed += 1
a.reverted.parent.mkdir(parents=True, exist_ok=True)
with a.reverted.open("a") as fh:
    for o, why in pick.items():
        fh.write(f"{o}  # {live[o]} ; {why}\n")
print(f"undid {len(pick)} rename(s) in {changed} files:")
for o, why in pick.items():
    print(f"  {live[o]} -> {o}   ({why})")
