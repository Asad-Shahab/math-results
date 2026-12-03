#!/bin/sh
set -eu
cd "$(dirname "$0")"
default=../f6-14040
[ -d "$default" ] || default=../erdos64-baseline
base="$(cd "${BASE:-$default}" && pwd)"
leanbin="${LEAN_BIN:-lean}"
if [ "${REPLAY_BASE:-1}" = 1 ]; then
  (cd "$base" && sh lean_check.sh)
fi
export LEAN_PATH="$PWD:$base${LEAN_PATH:+:$LEAN_PATH}"
"$leanbin" --version
for m in WeightedProjection MixedWitness EnumeratedTransport MixedCharge ShortAgreement MixedLocal MixedGraph MixedDegree MixedCardinality MixedAssemble Bipartite HalfCertificate HalfRun HalfLeaf0 HalfLeaf1 HalfLeaf2 HalfLeaf3 HalfLeaf4 HalfLeaf5 HalfLeaf6 HalfLeaf7 HalfLeaf8 HalfLeaf9 HalfLeaf10 HalfLeaf11 HalfLeaf12 HalfLeaf13 HalfLeaf14 HalfLeaf15 HalfLeaf16 HalfLeaf17 HalfRows0 HalfRows1 HalfRows2 HalfRows3 HalfRows4 HalfRows5 HalfRows6 HalfRows7 HalfRows8 HalfRows9 HalfRows10 HalfRows11 HalfRows12 HalfRows CycleSum CycleSplit MinCycleChecks MixedBaseCharge FinalMixed; do
  printf '\n== %s ==\n' "$m"
  "$leanbin" -o "$m.olean" "$m.lean"
done
if [ -n "${MATHLIB_PROJECT:-}" ]; then
  P="$(cd "$MATHLIB_PROJECT" && lake env printenv LEAN_PATH)"
  export LEAN_PATH="$LEAN_PATH:$P"
  for m in MixedMathlib FinalMixedMathlib; do
    printf '\n== %s ==\n' "$m"
    "$leanbin" -o "$m.olean" "$m.lean"
  done
fi
