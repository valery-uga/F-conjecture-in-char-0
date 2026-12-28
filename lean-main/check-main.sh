#!/bin/sh
# Second build step. verify.sh first compiles FullProof in a fresh directory.
set -eu
src=$(cd "$(dirname "$0")" && pwd)
build=$(cd "${1:?Supply the build directory}" && pwd)
cd "$src"
cmp FullProof.lean "$build/FullProof.lean"
test -s "$build/FullProof.olean"
export LEAN_PATH="$build:${LEAN_PATH:?Supply the Mathlib search path}"
export LEAN_NUM_THREADS=1
{
  lean --version
  echo "Rebuilding the geometry and theorem with warnings as errors."
  for name in DenseMaps ParameterLine CanonicalLine Infinity RestrictedPartition \
      CurveClasses PullbackDegree ModuliFacts Families Separation MainTheorem PrescribedRoot
  do
    echo "Checking $name.lean"
    lean -j1 -M 7200 -DwarningAsError=true -R . -o "$build/$name.olean" "$name.lean"
  done
} > "$build/compile.log" 2>&1
cat "$build/compile.log"
lean -j1 -M 7200 -DwarningAsError=true --run Audit.lean > "$build/dependencies.log"
cat "$build/dependencies.log"
lean -j1 -M 7200 -DwarningAsError=true Statements.lean > "$build/statements.txt"
set -- PrescribedRoot ZeroMain.theorem_1_1 ZeroMain.theorem_1_1_at_root \
  ZeroMain.uniform_separation ZeroMain.c_spec ZeroMain.c_embedding \
  ZeroMain.Space.Retain.on_family ZeroMain.CurveClasses.Forget.on_F ZeroMain.infinity_outside
if [ -n "${SECOND:-}" ]; then
  "$SECOND" "$@" > "$build/second.log" &
  other=$!
fi
lean -j1 -M 9000 --run FromScratch.lean "$@" > "$build/fresh.log"
cat "$build/fresh.log"
if [ -n "${SECOND:-}" ]; then
  wait "$other"
  cat "$build/second.log"
fi
