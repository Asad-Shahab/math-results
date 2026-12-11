# Ben Green's Open Problem 17(ii)

For every fixed positive density, sufficiently high-dimensional subsets of finite ternary vector spaces contain a positive proportion of the ordered three-term progressions with nonzero binary step.

[Challenge.lean](Challenge.lean) matches the fixed-density counting clause in [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/GreensOpenProblems/17.lean), with the finite ternary vector space written explicitly. The theorem counts ordered pairs (starting vertex, step), excludes the zero step, and allows the positive constant and the dimension cutoff to depend on density. It does not address Part (i).

[Solution.lean](Solution.lean) proves the statement from the substantive Lean development included here. See the [written argument and proof map](https://github.com/Asad-Shahab/math-results/tree/e3629494a4b8250311ef0eaa202b9473665f8839/binary-step-counting/docs/proof.md) and [rebuild and audit notes](https://github.com/Asad-Shahab/math-results/tree/e3629494a4b8250311ef0eaa202b9473665f8839/binary-step-counting/docs/verification.md). The notes also describe a separate Gaussian theorem which is not submitted or compared in this snapshot. No human peer review is claimed.
