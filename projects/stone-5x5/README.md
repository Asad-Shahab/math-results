# Stone's conjecture for real matrices of order five

An independent Lean formalization of the order-five case: every real 5-by-5 fully semimonotone Q₀ matrix has nonnegative principal minors, including when diagonal entries are zero. This is not a proof in all orders.

**Prior work:** Murthy and Parthasarathy proved the positive-diagonal order-five case in [1995](https://doi.org/10.1137/S0895479893253604). Biswas and Murthy announced the order-five result in 1997, as documented in [arXiv:2611.38511](https://arxiv.org/abs/2611.38511). This repository presents this work as an independent proof and formalization of that order-five result, without a priority claim.

**Time to the order-five announcement:** About 16 years, from Stone’s 1981 conjecture to the 1997 announcement. The general all-order conjecture is a separate question. See the [timeline](../../TIMELINE.md).

**Review:** Read [the Lean theorem](StoneOrderFive.lean) and [the formal proof map and replay instructions](kernel-status.md) first. The [working argument](order-five.md) describes the pivot and signed-cycle route. The replay notes pin Lean 4.35.0-rc2 and Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55 and record the prior kernel checks.
