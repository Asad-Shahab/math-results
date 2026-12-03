# Math Results

Mathematical results with written arguments, Lean proofs, and instructions to reproduce the checks.

“Time open” is rounded to the nearest year. It runs from the earliest documented formulation used here to the recorded resolution or check. For previously resolved problems it ends at the earlier result, not at our formalization. See the [sourced timeline](TIMELINE.md) for exact dates and qualifications. These spans do not establish priority.

## Results

| **Result** | **What is proved** | **Project and proof** | **Time open (nearest year)** |
| --- | --- | --- | --- |
| **[Erdős Problem 809](projects/erdos-809/README.md)** | The seven-cycle case of the Burr–Erdős–Graham–Sós anti-Ramsey conjecture. The accompanying Lean development also verifies the longer odd-cycle cases proved by Bucić, Chen and Ma. | [Paper](https://arxiv.org/abs/2609.38286) · [Lean repo](https://github.com/Asad-Shahab/erdos-809-lean) · [Palomar v1](https://palomar-registry.org/entry?id=PALOMAR-2026-10-09-000006&version=1) | 37 years (seven-cycle case) |
| **Ben Green's Open Problem 17(ii)** | At every fixed positive density, a subset of the ternary cube contains a positive fraction of all binary-step three-term progressions for sufficiently large dimension. The zero step is excluded. | [`Green17.green_17.parts.ii`](projects/binary-step-counting/Solution.lean) | 11 years (since the equivalent 2015 question) |
| **Bhangale–Khot–Liu–Minzer Conjecture 6.1** | For the Gaussian law specified in Equation (18), the probability that all three roles land in the same measurable set of marginal mass at least $\alpha$ is bounded below by a positive constant depending only on $\alpha$, not on dimension. | [`Green17.GaussianCounting.bklm_conjecture_6_1`](projects/binary-step-counting/Green17/Gaussian61Conclusion.lean) | 0 years (about 3 months) |
| **[Graffiti.pc #258](projects/graffiti/258/README.md)** | Proves that the total domination number times the maximum spanning-tree leaf count is at least twice the largest even-distance neighborhood. | [Written proof](projects/graffiti/258/PROOF.md) · [Lean](projects/graffiti/258/Solution.lean) | 20 years |
| **[Graffiti.pc #259](projects/graffiti/259/README.md)** | Proves the total-domination and spanning-tree leaf bound for the external neighborhood of maximum-degree vertices. | [Written proof](projects/graffiti/259/PROOF.md) · [Lean](projects/graffiti/259/Solution.lean) | 20 years |
| **[Graffiti.pc #260](projects/graffiti/260/README.md)** | Proves the analogous bound for the external neighborhood of peripheral vertices. | [Written proof](projects/graffiti/260/PROOF.md) · [Lean](projects/graffiti/260/Solution.lean) | 20 years |
| **[Graffiti.pc #271](projects/graffiti/271/README.md)** | Bounds twice the distance between maximum-degree vertices by the square of the total domination number. | [Written proof](projects/graffiti/271/PROOF.md) · [Lean](projects/graffiti/271/Solution.lean) | 20 years |
| **[Graffiti.pc #299](projects/graffiti/299/README.md)** | Bounds the total domination number by the annihilation number plus the number of degree-two vertices. | [Written proof](projects/graffiti/299/PROOF.md) · [Lean](projects/graffiti/299/Solution.lean) | 20 years |
| **[Graffiti.pc #305](projects/graffiti/305/README.md)** | Proves the complement-edge neighborhood bound when the complement has an edge; handles complete graphs separately. | [Written proof](projects/graffiti/305/PROOF.md) · [Lean](projects/graffiti/305/Solution.lean) | 20 years |
| **[Graffiti.pc #324](projects/graffiti/324/README.md)** | Refutes the printed outer-overbar reading and proves the reading without the outer overbar. | [Written proof](projects/graffiti/324/graffiti-324-both-readings.md) · [Disproof in Lean](projects/graffiti/324/PrintedCounterexample.lean) · [Proof in Lean](projects/graffiti/324/Unbarred.lean) | 20 years |
| **[Graffiti.pc #356](projects/graffiti/356/README.md)** | Proves the tree bound on total domination in terms of mean positive distance to the leaves, with a stronger factor of two. | [Written proof](projects/graffiti/356/graffiti-356-proof.md) · [Lean](projects/graffiti/356/Graffiti356.lean) | 18 years |
| **[Graffiti.pc #367](projects/graffiti/367/README.md)** | Proves the unique-degree-mode reading and refutes the reading that allows a tie. | [Written proof](projects/graffiti/367/graffiti-367-proof.md) · [Lean](projects/graffiti/367/Graffiti367.lean) | 18 years |

Green #17(ii) and Gaussian 6.1 share [one Lean project](projects/binary-step-counting/README.md) because the Gaussian proof uses the binary-step counting bound. See the [written arguments](projects/binary-step-counting/docs/proof.md) and [reproduction and audit notes](projects/binary-step-counting/docs/verification.md). Part (i) of Green's problem is not claimed. The independent rebuild of these two results was not human peer review or Palomar verification. Erdős #809 is registered in Palomar and remains in its own repository.

For the graph conjectures, see the [original Graffiti.pc catalogue](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html) and the [project index](projects/graffiti/README.md). Graffiti.pc problems are not Erdős problems.

## Formalizations of earlier results

| **Result** | **What is proved** | **Project and proof** | **Time open (nearest year)** |
| --- | --- | --- | --- |
| **[Graffiti.pc #315](projects/graffiti/315/README.md)** | Formalizes the result that all minimal total dominating sets are minimum when the independence number equals the leaf count. Previously proved by Gebendorfer. | [Written proof](projects/graffiti/315/PROOF.md) · [Lean](projects/graffiti/315/Solution.lean) | 19 years |
| **[Graffiti.pc #317](projects/graffiti/317/README.md)** | Formalizes the induced-tree criterion for all minimal total dominating sets to be minimum. Previously proved by Gebendorfer. | [Written proof](projects/graffiti/317/PROOF.md) · [Lean](projects/graffiti/317/Solution.lean) | 19 years |
| **[Stone’s conjecture, order five](projects/stone-5x5/README.md)** | Formalizes the real $5\\times5$ case, including zero diagonal entries. Not an all-orders proof. Biswas and Murthy announced the order-five result in 1997. | [Written argument](projects/stone-5x5/order-five.md) · [Lean](projects/stone-5x5/StoneOrderFive.lean) · [Replay](projects/stone-5x5/kernel-status.md) | 16 years (to the order-five announcement) |
