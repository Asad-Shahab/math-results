# Graffiti.pc Conjecture 356

Complete proof of the exact all-tree statement, with a stronger factor-2 bound.
The mathematical proof is in `graffiti-356-proof.md`.

## Replay

With elan installed:

```sh
lake exe cache get
lake build
lake env lean --trust=0 Graffiti356/Finish.lean
```

Pinned toolchain: Lean 4.35.0-rc2, mathlib commit
`065356127b1dc0016f66b7283ce0ce2c4055aa55`.

- `Graffiti356.conjecture356`: the original claim. Multiplying by the
  positive number of nonleaves replaces the average by an exact natural-number
  inequality.
- `Graffiti356.twice_mean_nearest_leaf`: the stronger bound, for every total
  dominating set. Its proof also shows the number of nonleaves is positive.
- `Graffiti356.leafDistance_pos_iff`: verifies that the denominator counts
  precisely the vertices whose distance to the set of leaves is positive.
- `Graffiti356.totalDominationNumber` takes the least cardinality of an actual
  total dominating set. `Graffiti356.centers` uses mathlib's graph center.
- The terminal commands report axiom dependencies. No numerical certification
  is substituted for the all-tree statement.

## Palomar verification package

The [standalone package](palomar/README.md) includes the [exact real-valued statement](palomar/Challenge.lean), [Lean proof](palomar/Solution.lean), and [Comparator configuration](palomar/comparator.json). The [pinned submission snapshot](https://github.com/Asad-Shahab/math-results/tree/464020a68e2db4a43fe3db094407096a888e7e17) passed [the full Palomar preflight](https://github.com/Asad-Shahab/math-results/actions/runs/48880638994). This is not a registry entry. Use the pinned snapshot for Palomar submission.

No claim of priority.
