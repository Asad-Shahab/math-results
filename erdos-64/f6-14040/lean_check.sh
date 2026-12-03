#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
leanbin="${LEAN_BIN:-lean}"
"$leanbin" --version
for module in Reach Cycle Orient Escape Input BaseChecks ShapeData ShapeProof Base Gadget GadgetProof CycleProjection CycleRotate CycleBudget CycleCrossLength Lift PortChecks PortProof BaseGirth Degree ConcreteNoCycles FinWitness Final; do
  printf '%s\n' "== $module =="
  "$leanbin" -o "$module.olean" "$module.lean"
done
