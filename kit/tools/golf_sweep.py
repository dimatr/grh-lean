#!/usr/bin/env python3
"""Proof-replacement sweep with kit/tools/Golf.lean, in parallel; Linux and Windows.

  python kit/tools/golf_sweep.py run     [--jobs N] [--tactics "exact?"] [--heartbeats 400000]
  python kit/tools/golf_sweep.py summary
  python kit/tools/golf_sweep.py apply   # write the replacements into grh-compact/src
  python kit/tools/golf_sweep.py revert  kit/logs/build-latest.log   # undo replacements a build rejected

Needs a finished build of the current tree (the modules' imports must be compiled; the swept file
itself is elaborated from source). One Lean process per module, each loads Mathlib (~4 GB), so the
default job count is min(cores, free RAM / 4.5 GB). Results: kit/golf/<Module>.tsv, one line per
accepted replacement: start_byte stop_byte decl replacement. Re-running skips finished modules.
"""
import argparse, concurrent.futures as cf, json, os, pathlib, platform, re, shutil, subprocess, sys, time
KIT = pathlib.Path(__file__).resolve().parent.parent
REPO = KIT.parent
PROJ = REPO / "grh-compact"
SRC = PROJ / "src"
OUT = KIT / "golf"
sys.path.insert(0, str(KIT / "tools"))
import official_tokens as ot


def free_ram_gb():
    try:
        if platform.system() == "Windows":
            import ctypes
            class MS(ctypes.Structure):
                _fields_ = [("dwLength", ctypes.c_ulong), ("dwMemoryLoad", ctypes.c_ulong),
                            ("ullTotalPhys", ctypes.c_ulonglong), ("ullAvailPhys", ctypes.c_ulonglong),
                            ("a", ctypes.c_ulonglong), ("b", ctypes.c_ulonglong), ("c", ctypes.c_ulonglong),
                            ("d", ctypes.c_ulonglong), ("e", ctypes.c_ulonglong)]
            m = MS(); m.dwLength = ctypes.sizeof(MS)
            ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(m))
            return m.ullAvailPhys / 2**30
        for l in open("/proc/meminfo"):
            if l.startswith("MemAvailable"):
                return int(l.split()[1]) / 2**20
    except Exception:
        pass
    return 16.0


def lake():
    exe = shutil.which("lake") or str(pathlib.Path.home() / ".elan" / "bin" / ("lake.exe" if os.name == "nt" else "lake"))
    return exe


def modules():
    fs = [f for f in SRC.rglob("*.lean") if f.name not in ("Statements.lean",)]
    return sorted(fs, key=lambda f: -f.stat().st_size)          # big first: better load balance


def run(a):
    OUT.mkdir(exist_ok=True)
    jobs = a.jobs or max(1, min(os.cpu_count() or 1, int(free_ram_gb() / 4.5)))
    todo = [f for f in modules() if not (OUT / (f.relative_to(SRC).with_suffix("").as_posix().replace("/", ".") + ".done")).exists()]
    print(f"{len(todo)} modules to sweep, {jobs} in parallel, tactics {a.tactics!r}", flush=True)
    golf = str(KIT / "tools" / "Golf.lean")

    def one(f):
        mod = f.relative_to(SRC).with_suffix("").as_posix().replace("/", ".")
        t0 = time.time()
        p = subprocess.run([lake(), "env", "lean", "--tstack=400000", "--run", golf, str(f), a.tactics, str(a.heartbeats)],
                           cwd=PROJ, capture_output=True, text=True, encoding="utf-8", errors="replace")
        (OUT / f"{mod}.tsv").write_text(p.stdout, encoding="utf-8")
        (OUT / f"{mod}.err").write_text(p.stderr[-4000:], encoding="utf-8")
        if p.returncode == 0:
            (OUT / f"{mod}.done").write_text("")
        return mod, p.stdout.count("\n"), p.returncode, time.time() - t0

    t_start = time.time()
    with cf.ThreadPoolExecutor(jobs) as ex:
        for i, (mod, hits, rc, dt) in enumerate(ex.map(one, todo), 1):
            el = time.time() - t_start
            print(f"[{i}/{len(todo)}] {mod}: {hits} hits, rc={rc}, {dt:.0f}s   (elapsed {el/60:.0f} min, "
                  f"eta {el/i*(len(todo)-i)/60:.0f} min)", flush=True)
    summary(a)


def hits():
    for t in sorted(OUT.glob("*.tsv")):
        f = SRC / (t.stem.replace(".", "/") + ".lean")
        if not f.exists():
            continue
        b = f.read_bytes()
        for l in t.read_text(encoding="utf-8").splitlines():
            parts = l.split("\t")
            if len(parts) != 4 or not parts[0].isdigit():
                continue
            s, e, decl, repl = int(parts[0]), int(parts[1]), parts[2], parts[3]
            old = b[s:e].decode("utf-8")
            new = ":= by " + repl
            save = len(ot.TOKEN_RE.findall(ot.strip_lean_comments(old))) - len(ot.TOKEN_RE.findall(new))
            if save > 0:
                yield f, s, e, decl, old, new, save


def summary(a):
    H = list(hits())
    tot = sum(h[6] for h in H)
    print(f"hits that save tokens: {len(H)}, tokens saved {tot} ({100*tot/1621827:.3f}%)")
    for h in sorted(H, key=lambda h: -h[6])[:25]:
        print(f"  {h[6]:5}  {h[0].relative_to(SRC)}  {h[3]}  ->  {h[5][:90]}")


def apply(a):
    by_file = {}
    for h in hits():
        by_file.setdefault(h[0], []).append(h)
    log = []
    for f, hs in by_file.items():
        b = f.read_bytes()
        for _, s, e, decl, old, new, save in sorted(hs, key=lambda h: -h[1]):
            assert b[s:e].decode("utf-8") == old, (f, decl)
            b = b[:s] + new.encode() + b[e:]
            log.append({"file": str(f.relative_to(SRC)), "decl": decl, "old": old, "new": new})
        f.write_bytes(b)
    (OUT / "applied.json").write_text(json.dumps(log, ensure_ascii=False, indent=0), encoding="utf-8")
    print(f"applied {len(log)} replacements in {len(by_file)} files; build next, then `revert <build log>` if it fails")


def revert(a):
    """put back the original proof of every applied replacement whose declaration has a build error"""
    log = json.loads((OUT / "applied.json").read_text(encoding="utf-8"))
    errs = re.findall(r"([\w/\\.]+\.lean):(\d+):\d+: error", pathlib.Path(a.log).read_text(encoding="utf-8", errors="replace"))
    bad = set()
    for path, ln in errs:
        rel = path.replace("\\", "/").split("src/")[-1]
        f = SRC / rel
        if not f.exists():
            continue
        lines = f.read_text(encoding="utf-8").split("\n")
        for i, r in enumerate(log):
            if r["file"] == rel and i not in bad:
                t = f.read_text(encoding="utf-8"); k = t.find(r["new"])
                if k >= 0:
                    start = t.count("\n", 0, k) + 1
                    # error inside this declaration: from its replacement line back to the decl start
                    if start - 30 <= int(ln) <= start + r["new"].count("\n") + 1:
                        bad.add(i)
    for i in sorted(bad):
        r = log[i]; f = SRC / r["file"]
        t = f.read_text(encoding="utf-8")
        f.write_text(t.replace(r["new"], r["old"], 1), encoding="utf-8")
        r["reverted"] = True
    (OUT / "applied.json").write_text(json.dumps(log, ensure_ascii=False, indent=0), encoding="utf-8")
    print(f"reverted {len(bad)} replacements; rebuild")


ap = argparse.ArgumentParser()
sp = ap.add_subparsers(dest="cmd", required=True)
r = sp.add_parser("run"); r.add_argument("--jobs", type=int, default=0)
r.add_argument("--tactics", default="exact?"); r.add_argument("--heartbeats", type=int, default=400000)
sp.add_parser("summary"); sp.add_parser("apply")
rv = sp.add_parser("revert"); rv.add_argument("log")
a = ap.parse_args()
{"run": run, "summary": summary, "apply": apply, "revert": revert}[a.cmd](a)
