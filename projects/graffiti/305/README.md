# Graffiti.pc Conjecture 305

This package proves the [catalogue inequality](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf#page=179) for every connected simple graph on more than two vertices whose complement has an edge. The maximum in the literal catalogue expression does not exist for a complete graph. The separate all-graph theorem supplies the correct bound two in that case.

- `PROOF.md`: mathematical proof and exact statement.
- `Solution.lean`: `WOW305.graffiti_pc_305_number` states the numerical inequality; `WOW305.graffiti_pc_305` gives a witnessing set. `WOW305.graffiti_pc_305_all_graphs` gives the all-graph extension.
- `verification.txt`: kernel output for the bundled source.

With Elan installed, run:
```sh
lake exe cache get
lake env lean --trust=0 Solution.lean
```
Lean 4.35.0-rc2, Mathlib commit `065356127b1dc0016f66b7283ce0ce2c4055aa55`. The standard axioms only. No `sorry` or custom axioms. Not submitted to a registry.
