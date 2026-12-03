# Graffiti.pc Conjecture 317

A proof of the full original [2007 conjecture](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf#page=186). The formal statement is `WOW317.graffiti_pc_317_treeNumber`. The equivalent witness version is `WOW317.graffiti_pc_317`. `MinimalTotal` tests deletion of one vertex at a time, equivalent to inclusion-minimality because total domination is monotone under superset.

`PROOF.md` contains a mathematical proof, `Solution.lean` the formal proof, and `verification.txt` the kernel-check receipt. Not submitted to a registry.

To reproduce from the extracted project, with Elan installed:
```sh
lake exe cache get
lake env lean --trust=0 Solution.lean
```
Lean 4.35.0-rc2, Mathlib commit `065356127b1dc0016f66b7283ce0ce2c4055aa55`.

## Attribution update

[Jonas J. Gebendorfer (July 2026)](https://doi.org/10.5281/zenodo.21650036) already proved the exact conjecture. The files here are an independent formalization, not a new mathematical solution.
