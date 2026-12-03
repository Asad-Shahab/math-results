# A 12,224-vertex graph avoiding the first five nontrivial powers of two



Lean verifies a cubic simple graph on exactly 12,224 vertices with no cycle of length 4, 8, 16, 32 or 64. This improves the prior 14,040-vertex certificate by 1,816 vertices. It is a finite Erdős #64 construction, not a counterexample to the full conjecture: a separate exact check exhibits a simple 128-cycle.

The 936-vertex cubic bipartite base and port orientation are inherited from the checked 14,040-vertex construction ([included baseline](../f6-14040/README.md)). At each of the 227 labels in short.txt substitute an H7 gadget. At the other 709 vertices use H15. The exact count, including the transport to Fin 12224, is checked in MixedCardinality.lean.

Each simple cycle that leaves a gadget projects to a simple base cycle: a fiber has three external edges and every used cut is crossed an even number of times. The weighted projection theorem charges one external edge per visited gadget plus the relevant lower bound on internal port-to-port distance. The [H7 and H15 gadgets](https://arxiv.org/html/2609.04686v1#S3) have charges 3 or 4 and 4 or 6 respectively, depending on whether the chosen port is used. Base girth, bipartiteness, and the minimum charge of 3 reduce the check to base lengths 16, 18 and 20. Finite half-walk checks certify a total charge at least 65 for those sizes. Internal cycles are excluded separately.

Use Lean leanprover/lean4:v4.35.0-rc2. To replay from a fresh baseline checkout, run:

    BASE=/path/to/f6-14040 LEAN_BIN=lean sh replay_mixed.sh

For the Mathlib adapter, use Mathlib commit 065356127b1dc0016f66b7283ce0ce2c4055aa55 (tag v4.35.0-rc2). In a Lake project pinned to that version, run lake build +Mathlib.Combinatorics.SimpleGraph.Paths. Set MATHLIB_PROJECT to its path when calling the same replay script. The final theorem names are:

- F614040.Mixed.exists_cubic_12224_noPowersThrough64
- F614040.Mixed.exists_cubic_12224_noPowersThrough64_mathlib

See FINITE_CERTIFICATE.md for independent Python reproducibility.

Both final theorem declarations were accepted by Lean and independently replayed by leanchecker. Their transitive axiom lists are `propext`, `Classical.choice`, and `Quot.sound` only. See `KERNEL-AUDIT.txt`.
