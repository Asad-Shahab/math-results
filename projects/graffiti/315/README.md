# Graffiti.pc Conjecture 315

Full [original statement](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html), in `WOW315.graffiti_pc_315`. Written proof: `PROOF.md`. Formal proof: `Solution.lean`. Verification output: `verification.txt`.

To reproduce from this directory with Elan installed:
```sh
lake exe cache get
lake env lean --trust=0 Solution.lean
```
Lean 4.35.0-rc2, Mathlib commit `065356127b1dc0016f66b7283ce0ce2c4055aa55`. Not submitted to a registry.

## Attribution update

[Jonas J. Gebendorfer (July 2026)](https://doi.org/10.5281/zenodo.21650036) already proved the exact conjecture. The files here are an independent formalization, not a new mathematical solution.
