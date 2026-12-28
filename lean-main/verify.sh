#!/bin/sh
# Run with 'lake env sh verify.sh' from this directory, or point
# MATHLIB_PACKAGES at an installed set of packages at the pinned revisions.
set -eu
src=$(cd "$(dirname "$0")" && pwd)
cd "$src"
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
if [ -n "${MATHLIB_PACKAGES:-}" ]; then
  LEAN_PATH=
  for d in "$MATHLIB_PACKAGES"/*/.lake/build/lib/lean; do
    if [ -d "$d" ]; then LEAN_PATH="${LEAN_PATH:+$LEAN_PATH:}$d"; fi
  done
  export LEAN_PATH
fi
: "${LEAN_PATH:?Run with lake env or supply MATHLIB_PACKAGES}"
build=$(mktemp -d "${TMPDIR:-/tmp}/theorem-1-1.XXXXXXXX")
echo "Build and logs in $build"
lean --version
cp FullProof.lean "$build/"
lean -j2 -M 11500 -DwarningAsError=true -R "$build" -o "$build/FullProof.olean" \
  "$build/FullProof.lean" > "$build/FullProof.log" 2>&1 ||
    { tail -40 "$build/FullProof.log"; exit 1; }
sh "$src/check-main.sh" "$build"
LEAN_PATH="$build:$LEAN_PATH" lean -j1 -M 7600 -DwarningAsError=true Assumptions.lean > "$build/assumptions.log"
cat "$build/assumptions.log"
