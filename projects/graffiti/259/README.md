# Graffiti.pc Conjecture 259

This proves the full original Conjecture 259 of Written on the Wall II, not Conjecture 258 or 260 and not an Erdős problem. The finite graph has at least two vertices, the standard domain in which total domination exists. See PROOF.md for the written derivation and Solution.lean for its Lean counterpart. The main declaration is WOW.graffiti_pc_259.

Lean 4.35.0-rc2 and Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55 are pinned. From this directory, obtain the Mathlib cache (lake exe cache get) and run lake env lean --trust=0 Solution.lean. The recorded check used the same pinned dependency environment. This package was not separately rebuilt from a fresh checkout.

Prior-art screen: the author’s catalogue labels the question open. The July 2026 claimed disproof was withdrawn after using the wrong invariant for L. Exact-title and statement searches across Left to Solve, Formal Conjectures, Palomar-indexed records and public literature did not turn up an earlier valid proof of #259; this does not establish first priority. The neighboring #261 already has a public result and is not a claim of this package.
