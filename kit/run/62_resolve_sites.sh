#!/usr/bin/env bash
# P4 helper: ask Lean which constant every `.leaf` shorthand resolves to where the .ilean index has
# no record (dedup_rename.py otherwise blocks those renames, and the fix loop guesses).
# Needs a finished build of the CURRENT tree. Writes kit/dedup/sites.tsv (60_dedup.sh picks it up).
#   ./kit/run/62_resolve_sites.sh            fresh run
#   RESUME=1 ./kit/run/62_resolve_sites.sh   continue an interrupted run
source "$(dirname "$0")/env.sh"
KINDS="${KINDS:-theorem,lemma,def,abbrev,instance,structure,class}"
[ "${RESUME:-0}" = 1 ] || rm -f "$KIT/dedup/sites.tsv"
# one Lean process per module, each loads Mathlib (~3 GB RSS): bound jobs by RAM
J=$(( $(awk '/MemAvailable/{print int($2/1048576)}' /proc/meminfo) / 4 )); [ "$J" -lt 1 ] && J=1
[ "$J" -gt "$JOBS" ] && J=$JOBS
say "Resolve unrecorded .leaf sites ($J at a time)"
"$PY" "$KIT/tools/resolve_sites.py" "$WORK" --jobs "$J" --kinds "$KINDS"
echo "kit/dedup/sites.tsv: $(wc -l < "$KIT/dedup/sites.tsv") rows"
