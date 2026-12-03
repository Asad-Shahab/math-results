# Graffiti.pc Conjecture 299

This package proves the full original statement for every finite connected simple graph on more than two vertices: its total domination number is at most its annihilation number plus its number of degree-two vertices.

- [Original catalogue, problem 299](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf#page=175)
- `PROOF.md`: written proof, including the prior transversal theorem and its proof.
- `Solution.lean`: self-contained Lean proof relative to the pinned Mathlib, including the transversal bound. The main declarations are `WOW299.graffiti_pc_299` and its constructive-inequality form `WOW299.graffiti_pc_299_witness`.
- `verification.txt`: kernel-check output for the exact bundled source.

## Reproduce

With Elan installed and run from this directory:

```sh
lake exe cache get
lake env lean --trust=0 Solution.lean
```

Lean 4.35.0-rc2; Mathlib commit `065356127b1dc0016f66b7283ce0ce2c4055aa55`. The theorem uses only `propext`, `Classical.choice`, and `Quot.sound`. No `sorry`, custom axioms, or native decision procedure. The theorem is the exact 2007 catalogue claim, not the separate stronger `a(G)+1` bound on all connected graphs. This package has not been published or submitted.
