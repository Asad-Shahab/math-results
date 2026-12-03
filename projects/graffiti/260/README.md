# Graffiti.pc Conjecture 260

Proof package for the full Conjecture 260 of Written on the Wall II. This is not an Erdős problem. The proof covers finite connected simple graphs of order at least two, the standard domain in which total domination exists.

- PROOF.md: full written argument.
- Solution.lean: Lean formalization, main declaration WOW.graffiti_pc_260. It includes the shared library and the companion exact theorem WOW.graffiti_pc_259.
- verification.txt: Lean version, Mathlib pin and kernel output.
- SHA256SUMS: package checksums.

Lean 4.35.0-rc2 and Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55 are pinned. Obtain the Mathlib cache with lake exe cache get, then run lake env lean --trust=0 Solution.lean. This standalone source was checked in the pinned dependency environment; the package was not separately rebuilt from a fresh checkout.

The original catalogue labels #260 open. Exact-title and statement searches across Left to Solve (no accessible exact target), Formal Conjectures, Palomar-indexed records and public literature did not reveal an earlier complete proof. This does not establish priority. Not submitted or publicly posted.
