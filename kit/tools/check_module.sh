#!/usr/bin/env bash
# Compile one module like `lake build` does (same options as lakefile.toml), against the existing
# .olean files of its imports. Usage: kit/tools/check_module.sh src/Path/To/Module.lean [more…]
# Prints errors, time and peak RSS. Exit 0 iff all given files compile without errors.
cd "$(dirname "$0")/../../grh-compact" || exit 2
export PATH="$HOME/.elan/bin:$PATH"
OPTS=(--tstack=400000 -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3
      -Dpp.unicode.fun=true -DmaxHeartbeats=4000000)
rc=0
for f in "$@"; do
  s=$(date +%s); log=$(mktemp)
  ( lake env lean "${OPTS[@]}" "$f" >"$log" 2>&1; echo $? >"$log.rc" ) & pid=$!; peak=0
  while kill -0 $pid 2>/dev/null; do
    m=$(ps -o rss= --ppid $pid 2>/dev/null | sort -n | tail -1)
    for x in $(pgrep -P $pid); do n=$(ps -o rss= --ppid $x 2>/dev/null | sort -n | tail -1); [ -n "$n" ] && [ "$n" -gt "${m:-0}" ] && m=$n; done
    [ -n "$m" ] && [ "$m" -gt "$peak" ] && peak=$m; sleep 1; done
  r=$(cat "$log.rc"); errs=$(grep -c ": error" "$log")
  echo "== $f: rc=$r errors=$errs $(( $(date +%s)-s ))s peak $((peak/1024))MB"
  grep -A4 ": error" "$log" | head -40
  [ "$r" = 0 ] && [ "$errs" = 0 ] || rc=1
  rm -f "$log" "$log.rc"
done
exit $rc
