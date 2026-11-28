# Math Results

Mathematical results with written arguments, Lean proofs, and instructions to reproduce the checks.

| Result | What is proved | Project and proof |
| --- | --- | --- |
| **[Erdős Problem 809](projects/erdos-809/README.md)** | The seven-cycle case of the Burr–Erdős–Graham–Sós anti-Ramsey conjecture. The accompanying Lean development also verifies the longer odd-cycle cases proved by Bucić, Chen and Ma. | [Paper](https://arxiv.org/abs/2609.38286) · [Lean repo](https://github.com/Asad-Shahab/erdos-809-lean) · [Palomar v1](https://palomar-registry.org/entry?id=PALOMAR-2026-10-09-000006&version=1) |
| **Ben Green's Open Problem 17(ii)** | At every fixed positive density, a subset of the ternary cube contains a positive fraction of all binary-step three-term progressions for sufficiently large dimension. The zero step is excluded. | [`Green17.green_17.parts.ii`](projects/binary-step-counting/Solution.lean) |
| **Bhangale–Khot–Liu–Minzer Conjecture 6.1** | For the Gaussian law specified in Equation (18), the probability that all three roles land in the same measurable set of marginal mass at least $\alpha$ is bounded below by a positive constant depending only on $\alpha$, not on dimension. | [`Green17.GaussianCounting.bklm_conjecture_6_1`](projects/binary-step-counting/Green17/Gaussian61Conclusion.lean) |

Green #17(ii) and Gaussian 6.1 are presented in one project because the Gaussian proof uses the binary-step counting bound. Start with the [project overview](projects/binary-step-counting/README.md), the [written arguments](projects/binary-step-counting/docs/proof.md), or the [reproduction and audit notes](projects/binary-step-counting/docs/verification.md).

Green #17(ii) and Gaussian 6.1 are Lean-verified and were independently rebuilt by a separate Codex reviewer. That review is not human peer review or Palomar verification. #809 is already registered in Palomar and remains in its own repository; this index links to it without duplicating its source. Part (i) of Green's problem is not claimed.
