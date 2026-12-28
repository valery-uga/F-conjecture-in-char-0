#!/bin/sh
# Run from lean-main with lake env sh ../lean-comparison/check.sh BUILD_DIR
set -eu
src=$(cd "$(dirname "$0")" && pwd)
build=$(cd "${1:?Supply the build directory printed by verify.sh}" && pwd)
cd "$src"
cmp ../lean-main/FullProof.lean "$build/FullProof.lean"
test -s "$build/FullProof.olean" || { echo "Missing $build/FullProof.olean" >&2; exit 1; }
out=$(mktemp -d "${TMPDIR:-/tmp}/f-conjecture-comparison.XXXXXXXX")
echo "Comparison build in $out"
export LEAN_PATH="$out:$build:${LEAN_PATH:?Run with lake env or supply LEAN_PATH}"
export LEAN_NUM_THREADS=1
for name in ZeroPaper PaperDensity PaperUpper PaperDirections PaperLocalisation PaperConclusion
do
  echo "Checking $name.lean"
  lean -j1 -M 6500 -DwarningAsError=true -R . -o "$out/$name.olean" "$name.lean"
done
for name in CheckRoutes CheckPaper
do
  lean -j1 -M 6500 -DwarningAsError=true --run "$name.lean"
done
