#!/usr/bin/env bash
# Level-3 P1 map: exclusive token mass of every declaration (dominator tree of the .ilean use
# graph). Writes kit/p1/dominance.md (+ .json). Needs a finished build of the current tree.
#   ./kit/run/75_dominance.sh [--top 80]
source "$(dirname "$0")/env.sh"
mkdir -p "$KIT/p1"
"$PY" "$KIT/tools/dominance.py" "$WORK" --out "$KIT/p1/dominance.md" "$@"
