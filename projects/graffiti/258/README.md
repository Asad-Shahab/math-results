# Graffiti.pc Conjecture 258

A complete affirmative answer to Ermelinda DeLaViña's 2007 Written on the Wall II conjecture. If (G) is a finite connected simple graph of order at least two, then the minimum total domination size times the maximum number of leaves in a spanning tree is at least twice the maximum size of an even-distance class about a vertex. Distance zero counts.

- `PROOF.md`: complete mathematical proof.
- `Solution.lean`: complete Lean proof, including the statement in terms of the three exact extremal quantities, `WOW258.graffiti_pc_258`.
- `verification.txt`: local axiom audit. Lean 4.35.0-rc2, pinned Mathlib. Only `propext`, `Classical.choice`, and `Quot.sound`; no proof placeholders or native decision procedure.

To replay with the pinned toolchain:

```sh
lake exe cache get Mathlib.Combinatorics.SimpleGraph.Acyclic Mathlib.Combinatorics.SimpleGraph.Bipartite Mathlib.Combinatorics.SimpleGraph.Metric Mathlib.Combinatorics.SimpleGraph.Star Mathlib.Tactic.Linarith
lake env lean --trust=0 Solution.lean
```

This proof has not been submitted to a registry or confirmed by an independent reviewer. The source catalogue still listed the conjecture as open when checked; prior-art searches found a retracted wrong-definition disproof but no prior proof of the intended claim.
