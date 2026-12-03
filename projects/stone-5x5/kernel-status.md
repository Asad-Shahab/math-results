# Stone’s conjecture for real matrices of order five

The theorem `StoneFive.Pivots.stone_order_five` proves that every real $5\times5$ matrix in $E_0^f\cap Q_0$ has nonnegative principal minors. The companion theorem `stone_order_five_explicit` expands both hypotheses. Its hypotheses quantify over every valid principal pivot and every real right-hand side. Both theorems are in [StoneOrderFive.lean](StoneOrderFive.lean#L50).

## Definitions and scope

For a set $S$ of coordinates, `minor A S` is the determinant of the principal submatrix on $S$. A pivot exchanges the input and output coordinates on $S$ in the linear relation $y=Ax$. The proofs `ppt_spec`, `pivot_valid`, `pivot_unique` and `fully_iff` establish that this exchange gives a unique matrix exactly when the principal minor is nonzero. The empty pivot gives $A$. Full semimonotonicity means that for every such pivot $B$ and every nonzero nonnegative vector $x$, some $i$ has $x_i>0$ and $(Bx)_i\ge0$.

For every $q\in\mathbb R^5$, the $Q_0$ hypothesis says that the existence of $x\ge0$ with $Ax+q\ge0$ implies the existence of $z\ge0$ with $Az+q\ge0$ and $z_i(Az+q)_i=0$ for every $i$. The conclusion covers all 31 nonempty principal minors, including the full determinant. The empty minor also occurs in Lean and equals one. These are the classes in Conjecture 1.1 and Definitions 2.1–2.2 of [Ghosh, v3](https://arxiv.org/html/2608.22829v3). Ghosh’s account identifies positive diagonal as the additional hypothesis in the earlier order-five theorem of [Murthy and Parthasarathy](https://epubs.siam.org/doi/10.1137/S0895479893253604).

## Proof

1. Choose a negative principal minor of least order across all valid pivots. The principal-minor pivot identity forces every nonempty proper principal minor of that core to vanish. The one-, two- and five-coordinate cases are excluded in [Reduction.lean](Reduction.lean).
2. For a three-core, the zeros and the determinant identify a directed three-cycle. A finite sign check leaves two adjacent positive edges. The ambient LCP contradiction excludes this case. Consequently every principal minor of size at most three is nonnegative in every pivot. See [ThreeCore.lean](ThreeCore.lean).
3. The support of a four-core is a directed four-cycle. A finite certificate on permutations and edge signs dispatches adjacent positives and leaves the positive and alternating sign patterns. Positive row scalings and simultaneous permutations preserve both original hypotheses. See [FourStructure.lean](FourStructure.lean) and [FrameTransport.lean](FrameTransport.lean).
4. In either normalized cycle, the exterior triple on a consecutive pair and the fifth coordinate has determinant zero. Nonnegativity in the core pivot gives one inequality, and nonnegativity in the original matrix gives the other. The alternating case also uses the exterior pair minors and the sign of the full determinant. These signs give a feasible right-hand side with no complementary solution in each remaining case. See [BorderMinors.lean](BorderMinors.lean) and [StoneOrderFive.lean](StoneOrderFive.lean).

## Kernel check and replay

The full source chain compiled in a fresh object directory using Lean `v4.35.0-rc2` (commit `11acb17ec6b07a8f9e9173e6845197929540936b`) and mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55`. For both end-to-end declarations, `#print axioms` reported exactly `propext`, `Classical.choice` and `Quot.sound`. The pinned `leanchecker` also successfully replayed all 13 project modules, each against its imports. The proof develops the order exclusions and the pivot invariances in Lean.

Run in the pinned mathlib checkout with `STONE_DIR` set to the absolute path of this source directory.

```sh
lake exe cache get Mathlib.LinearAlgebra.Matrix.Block Mathlib.Data.Finset.SymmDiff \
  Mathlib.Basic.Real.Basic Mathlib.Tactic.Abel Mathlib.Tactic.FinCases \
  Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Tactic.Push \
  Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.LinearAlgebra.Matrix.Determinant.Basic \
  Mathlib.Data.Finset.Sort Mathlib.Logic.Equiv.Fintype
export STONE_DIR
export STONE_BUILD="$(mktemp -d)"
lake env sh -c '
  set -e
  export LEAN_PATH="$STONE_BUILD:$LEAN_PATH"
  for unit in Pivots FiveCore Reduction Normalize LabelledCore ThreeCore FrameTransport \
              CoreShape FourStructure CycleExtension Alternating BorderMinors StoneOrderFive
  do
    lean --root="$STONE_DIR" -o "$STONE_BUILD/$unit.olean" "$STONE_DIR/$unit.lean"
    leanchecker -v "$unit"
  done
'
```
