#!/usr/bin/env bash
# Pack this tree's compiled project files (grh-compact/.lake/build) so Claude's sandbox can check
# single modules with real Lean. Mathlib is NOT packed: the sandbox fetches it itself.
#   ./kit/run/80_pack_build.sh       -> kit/pack/grh-build-<commit>.tar.zst[.partNN] + upload command
source "$(dirname "$0")/env.sh"
command -v zstd >/dev/null || { echo "install zstd first (apt install zstd)"; exit 1; }
SHA=$(git -C "$REPO" rev-parse --short HEAD)
[ -z "$(git -C "$REPO" status --porcelain -- "$WORK/src")" ] || { echo "grh-compact/src has uncommitted changes: commit or restore first"; exit 1; }
say "Make sure the build matches commit $SHA"
"$KIT/run/20_build.sh"
OUT="$KIT/pack"; mkdir -p "$OUT"; rm -f "$OUT"/grh-build-*
F="$OUT/grh-build-$SHA.tar.zst"
say "Pack .lake/build (oleans, ileans) -> $F"
tar -C "$WORK/.lake" --exclude='build/ir' -cf - build | zstd -T0 -12 -o "$F"
ls -la "$F"
if [ "$(stat -c %s "$F")" -gt 1950000000 ]; then
  split -b 1900M -d "$F" "$F.part"; rm "$F"; ls -la "$OUT"
fi
echo
echo "Upload (GitHub CLI, or the release page of dimatr/lean-cache in the browser):"
echo "  gh release create grh-build-$SHA $OUT/grh-build-$SHA.tar.zst* -R dimatr/lean-cache -t 'grh-compact build $SHA' -n 'lake build output of dimatr/grh-lean grh-compact at $SHA (Lean v4.35.0, Mathlib 56a00585)'"
