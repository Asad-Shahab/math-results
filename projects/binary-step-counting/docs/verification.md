# Reproduction and verification

## Checked statements

- [`Green17.green_17.parts.ii`](../Solution.lean): uniform positive lower bound at fixed density for ordered nonzero binary-step progressions for sufficiently large dimension, with no part (i) claim.
- [`Green17.GaussianCounting.bklm_conjecture_6_1`](../Green17/Gaussian61Conclusion.lean): for each positive marginal density, a positive same-set hitting bound uniform in Gaussian dimension.
- [`Green17.GaussianCounting.gaussian61_expectedProduct`](../Green17/Gaussian61MomentInterpretation.lean): the actual Gaussian Hermitian and pseudo-covariance entries. The model follows the displayed Eq. (18) and the paper's proper Gaussian convention.

## Build and axiom audit

Use the committed lockfile. The Lean pin is `leanprover/lean4:v4.35.0-rc2`, with Mathlib at `065356127b1dc0016f66b7283ce0ce2c4055aa55`.

```sh
git rev-parse HEAD
lake env lean --version
lake exe cache get
lake build Solution Challenge Green17.Gaussian61MomentInterpretation Green17.Gaussian61Conclusion
lake env lean --stdin <<'LEAN'
import Solution
import Green17.Gaussian61MomentInterpretation
import Green17.Gaussian61Conclusion
#check Green17.green_17.parts.ii
#print axioms Green17.green_17.parts.ii
#check Green17.GaussianCounting.bklm_conjecture_6_1
#print axioms Green17.GaussianCounting.bklm_conjecture_6_1
#print axioms Green17.GaussianCounting.gaussian61_expectedProduct
LEAN
```

The three audited declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`. The [Challenge](../Challenge.lean) deliberately leaves the theorem unproved and is not in the Solution's import closure. Do not put Challenge and Solution into the same audit environment: the two files give separate declarations under the same names.

A separate Codex reviewer independently reconstructed the pinned source tree, verified its nine dependency revisions, ran the four-target build to completion (4,178 jobs), and audited the named declarations. It checked the Green statement and both counting definitions against the [pinned catalogue](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/GreensOpenProblems/17.lean) in separate Lean environments. It also checked the Gaussian signs, conjugate channels, centering, and role ordering against [Eq. (18)](https://arxiv.org/html/2608.17365v1#S6), and traced the same-set transfer through the weak limit. The reviewer reported no identified gap in either scoped result. This was not human peer review or an end-to-end Palomar Comparator run.

The written guide describes the supporting Lean lemmas and the ordinary mathematical argument. In the case of the technical Green limit construction, it is a map into the checked derivations, not a self-contained rederivation of every intermediate lemma.
