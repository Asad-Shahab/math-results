# Graffiti.pc Conjecture 367

This project resolves both readings of “most frequently occurring degree.”
See the accompanying written proof for the statement and details.

- `Graffiti367.conjecture367` proves the original inequality when degree 2 is
  the unique mode. `Graffiti367.conjecture367_strict` only assumes there are
  strictly more degree-two vertices than leaves.
- `Graffiti367.counterexample367_ties` refutes the reading that allows degree 2
  to be tied for first place, with an explicit twelve-vertex tree.
- `Graffiti367.gamma12` certifies the counterexample's exact total domination
  number, 5. `Graffiti367.tied4` supplies the four-vertex path example.
- `Graffiti367.parity_bound` is the all-tree counting inequality used in both
  proofs.

Replay with the pinned Lean 4.35.0-rc2 and mathlib:

```sh
lake exe cache get
lake build
lake env lean --trust=0 Graffiti367/Bounds.lean
lake env lean --trust=0 Graffiti367/Witness.lean
```

No registry submission or claim of priority.
