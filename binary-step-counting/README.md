# Binary-step progression counts and Gaussian same-set hitting

Let $A\subseteq\mathbb F_3^n$ have density at least $\alpha>0$. We prove that for sufficiently large $n$, there are at least $c(\alpha)6^n$ ordered pairs $(x,d)$ with $d\in\{0,1\}^n\setminus\{0\}$ and $x,x+d,x+2d\in A$. This answers the fixed-density counting question in Ben Green's Problem 17(ii). It also answers the six-atom same-set-hitting question of Hązła, Holenstein and Mossel.

As a consequence, the same set has a positive simultaneous hitting probability in the three roles of the singular proper complex Gaussian law of Bhangale, Khot, Liu and Minzer's Equation (18). The lower bound is uniform in dimension, as required by their Conjecture 6.1.

- [Written arguments and Lean proof map](docs/proof.md)
- [Exact scope, reproduction and independent rebuild](docs/verification.md)
- [Green statement and proof](Solution.lean) and [independently stated Challenge](Challenge.lean)
- [Gaussian conclusion](Green17/Gaussian61Conclusion.lean) and [actual covariance and pseudo-covariance calculation](Green17/Gaussian61MomentInterpretation.lean)

## Green #17(ii) Palomar package

The [standalone package](palomar-green-17-ii/README.md) contains the exact Green statement, proof, and Comparator configuration. Use the [pinned root-layout snapshot](https://github.com/Asad-Shahab/math-results/tree/6c50b9b112f7836a7ce1d2883a181dec80e10609) for the form; that exact commit passed the [full preflight](https://github.com/Asad-Shahab/math-results/actions/runs/48894020008). This is not a registry entry and does not include the Gaussian result.

## Build

From this project directory, use elan and the pinned Lean/Mathlib release candidate:

```sh
lake exe cache get
lake build Solution Challenge Green17.Gaussian61MomentInterpretation Green17.Gaussian61Conclusion
```

The fixed-density theorem does not settle Green #17(i), and the Gaussian theorem does not address the broader covariance question posed after Conjecture 6.1. The constants here are existential. The formalization is distributed under the repository's [Apache-2.0 license](../LICENSE).

## Sources

- Ben Green, [*100 Open Problems*, Problem 17](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.17).
- Jakub Hązła, Thomas Holenstein and Elchanan Mossel, [*Product Space Models of Correlation*, §1.5.2](https://arxiv.org/html/1509.06191v3#S1.SS5.SSS2), Discrete Analysis (2018).
- Amey Bhangale, Subhash Khot, Yang P. Liu and Dor Minzer, [*A Counting Lemma for Somewhat Restricted 3-APs*, §6](https://arxiv.org/html/2608.17365v1#S6), Equation (18) and Conjecture 6.1.
- [Formal Conjectures, Green #17](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/GreensOpenProblems/17.lean), source of the formal benchmark statement. The adapted Challenge retains the upstream copyright notice.

AI assistance was substantive in mathematical development, formalization, documentation, and checking. The verification notes distinguish Lean and independent Codex checks from human peer review.
