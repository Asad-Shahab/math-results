# Math Results

Mathematical results with written arguments, Lean proofs, and instructions to reproduce the checks.

## Results

| **Result** | **What is proved** | **Project and proof** | **Time open** |
| --- | --- | --- | --- |
| **[Erdős Problem 809](erdos-809/README.md)** | The seven-cycle case of the Burr–Erdős–Graham–Sós anti-Ramsey conjecture. The accompanying Lean development also verifies the longer odd-cycle cases proved by Bucić, Chen and Ma. | [Paper](https://arxiv.org/abs/2609.38286) · [Lean repo](https://github.com/Asad-Shahab/erdos-809-lean) · [Palomar v1](https://palomar-registry.org/entry?id=PALOMAR-2026-10-09-000006&version=1) | 37 years (seven-cycle case) |
| **[Ben Green's Open Problem 17(ii)](binary-step-counting/README.md)** | At every fixed positive density, a subset of the ternary cube contains a positive fraction of all binary-step three-term progressions for sufficiently large dimension. The zero step is excluded. | [Written proof](binary-step-counting/docs/proof.md) · [Lean](binary-step-counting/Solution.lean) | 11 years (since the equivalent 2015 question) |
| **Bhangale–Khot–Liu–Minzer Conjecture 6.1** | For the Gaussian law specified in Equation (18), the probability that all three roles land in the same measurable set of marginal mass at least $\alpha$ is bounded below by a positive constant depending only on $\alpha$, not on dimension. | [Project](binary-step-counting/README.md) · [Lean](binary-step-counting/Green17/Gaussian61Conclusion.lean) | 3 months |
| **[Graffiti.pc #258](graffiti/258/README.md)** | Proves that the total domination number times the maximum spanning-tree leaf count is at least twice the largest even-distance neighborhood. | [Written proof](graffiti/258/PROOF.md) · [Lean](graffiti/258/Solution.lean) | 20 years |
| **[Graffiti.pc #259](graffiti/259/README.md)** | Proves the total-domination and spanning-tree leaf bound for the external neighborhood of maximum-degree vertices. | [Written proof](graffiti/259/PROOF.md) · [Lean](graffiti/259/Solution.lean) | 20 years |
| **[Graffiti.pc #260](graffiti/260/README.md)** | Proves the analogous bound for the external neighborhood of peripheral vertices. | [Written proof](graffiti/260/PROOF.md) · [Lean](graffiti/260/Solution.lean) | 20 years |
| **[Graffiti.pc #271](graffiti/271/README.md)** | Bounds twice the distance between maximum-degree vertices by the square of the total domination number. | [Written proof](graffiti/271/PROOF.md) · [Lean](graffiti/271/Solution.lean) | 20 years |
| **[Graffiti.pc #299](graffiti/299/README.md)** | Bounds the total domination number by the annihilation number plus the number of degree-two vertices. | [Written proof](graffiti/299/PROOF.md) · [Lean](graffiti/299/Solution.lean) | 20 years |
| **[Graffiti.pc #302: sharp factor 2](graffiti/302/README.md)** | Proves that 2 is the smallest universal multiplier for the original total domination bound. The disproof at factor 1 was already public. | [Written proof](graffiti/302/README.md#proof) · [Lean](graffiti/302/Optimal302.lean) | Not applicable (follow-up) |
| **[Graffiti.pc #305](graffiti/305/README.md)** | Proves the complement-edge neighborhood bound when the complement has an edge; handles complete graphs separately. | [Written proof](graffiti/305/PROOF.md) · [Lean](graffiti/305/Solution.lean) | 20 years |
| **[Graffiti.pc #324](graffiti/324/README.md)** | Refutes the printed outer-overbar reading and proves the reading without the outer overbar. | [Written proof](graffiti/324/graffiti-324-both-readings.md) · [Disproof in Lean](graffiti/324/PrintedCounterexample.lean) · [Proof in Lean](graffiti/324/Unbarred.lean) | 20 years |
| **[Graffiti.pc #356](graffiti/356/README.md)** | Proves the tree bound on total domination in terms of mean positive distance to the leaves, with a stronger factor of two. | [Written proof](graffiti/356/graffiti-356-proof.md) · [Lean](graffiti/356/Graffiti356.lean) | 18 years |
| **[Graffiti.pc #367](graffiti/367/README.md)** | Proves the unique-degree-mode reading and refutes the reading that allows a tie. | [Written proof](graffiti/367/graffiti-367-proof.md) · [Lean](graffiti/367/Graffiti367.lean) | 18 years |
| **[Graffiti.pc #384b](graffiti/384b/README.md)** | Proves the 2-domination bound from the number of distinct local triangle counts, for every connected simple graph with more than two vertices. | [Written proof](graffiti/384b/PROOF.md) · [Lean source](graffiti/384b/lean-384b.tar.xz) | 17 years |
| **[Graffiti.pc #436c](graffiti/436c/README.md)** | Proves the full 2-independence bound, including the first-step case with an independent dominator set not covered by the earlier bounds. | [Written proof](graffiti/436c/PROOF.md) · [Lean](graffiti/436c/Solution.lean) | 15 years (remaining case) |

## Formalizations of earlier results

| **Result** | **What is proved** | **Project and proof** | **Time open** |
| --- | --- | --- | --- |
| **[Graffiti.pc #315](graffiti/315/README.md)** | Formalizes the result that all minimal total dominating sets are minimum when the independence number equals the leaf count. Previously proved by Gebendorfer. | [Written proof](graffiti/315/PROOF.md) · [Lean](graffiti/315/Solution.lean) | 19 years |
| **[Graffiti.pc #317](graffiti/317/README.md)** | Formalizes the induced-tree criterion for all minimal total dominating sets to be minimum. Previously proved by Gebendorfer. | [Written proof](graffiti/317/PROOF.md) · [Lean](graffiti/317/Solution.lean) | 19 years |
| **[Stone’s conjecture, order five](stone-5x5/README.md)** | Formalizes the real $5\times5$ case, including zero diagonal entries. Not an all-orders proof. Biswas and Murthy announced the order-five result in 1997. | [Written argument](stone-5x5/order-five.md) · [Lean](stone-5x5/StoneOrderFive.lean) · [Replay](stone-5x5/kernel-status.md) | 16 years (to the order-five announcement) |

## Partial results

| **Result** | **What is proved** | **Project and proof** |
| --- | --- | --- |
| **[Erdős Problem 64: finite avoidance bound](erdos-64/README.md)** | A 12,224-vertex cubic graph avoids cycles of length 4, 8, 16, 32 and 64. It has a 128-cycle, so it does not disprove #64. | [Construction and replay](erdos-64/README.md) · [Lean](erdos-64/f6-12224/FinalMixedMathlib.lean) |
