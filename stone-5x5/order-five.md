# Stone’s conjecture in order five

**Claim.** For every real 5 by 5 matrix A, if every valid principal pivotal transform (including the empty pivot) of A is semimonotone, and if for every real q feasibility of the LCP (q,A) implies its solvability, then every principal minor of A is nonnegative. The argument below combines published reductions with a new explicit obstruction for the alternating four-cycle extension. It makes no assertion about larger orders.

A feasible pair satisfies z ≥ 0 and w = Az+q ≥ 0. A solution additionally satisfies z_i w_i = 0 for each i. A matrix M is semimonotone when every nonzero z ≥ 0 admits i with z_i > 0 and (Mz)_i ≥ 0.

## Reduction to a signed cycle

Suppose A were a counterexample. By Ghosh v3, Theorems 5.6–5.7 and Corollary 5.8 (using Murthy–Parthasarathy Theorem 3.5), some four-index set C has det B < 0, where B=A[C,C]. Every minor of orders one through three is nonnegative in A and in M=A^C, because both classes are invariant under valid PPTs. Write D(J) for the principal minor of A on J. The pivot identity gives det M[J,J] = D(C △ J)/D(C).

For nonempty proper S ⊂ C, use J=C∖S. The two orders are at most three, hence D(S) ≥ 0 and D(S)/D(C) ≥ 0. Thus D(S)=0. Moreover, for any distinct i,j ∈ C and the exterior index e, use J=(C∖{i,j})∪{e}. Both minors have order three. Thus D({i,j,e})=0. Both vanishing statements hold in either frame since pivoting C is involutive and det M[C,C]=1/det B<0.

Associate the directed edge i→j to each nonzero b_ij. The singleton and pair equalities eliminate loops and opposite edge pairs. On three indices, the determinant now has only the two oriented triangle products, which cannot both be nonzero in the absence of opposite edges. Its vanishing eliminates directed triangles. Since det B ≠ 0, a nonzero permutation term covers all four vertices with directed cycles. The only possible cover is one directed four-cycle. A reverse cycle edge would create a two-cycle, and either direction of either diagonal would create a directed triangle. Therefore these four edges are the entire support. Inversion reverses the cycle and reciprocates its edge weights.

Ghosh, Corollary 5.11, gives a simultaneous permutation of B⁻¹ of block shape 2+2. The off-diagonal blocks are entrywise nonnegative, and each diagonal block is strictly upper triangular with nonpositive entries. Consequently at most two cycle edges are negative, and if two are negative they have disjoint endpoints. Because det B is minus the product of the four weights, the number of negative edges is even. Therefore the cycle is either positive or has alternating signs.

Positive row scaling normalizes each core weight to modulus one. More explicitly, for positive diagonal L,R the change (z,w,q) ↦ (R⁻¹z,Lw,Lq) identifies the feasible pairs and the complementary solutions for A and LAR. After pivoting, the same change holds with the row and column scale factors swapped and inverted on the pivoted coordinates. Positive diagonal factors preserve the semimonotonicity condition, and simultaneous reindexing preserves all these properties. This justifies row normalization in both cases.

## Positive cycle

In cycle order, w_i=z_{i+1}+c_i s+q_i modulo four, w_e=d·z+a s+t. We have a≥0. The mixed triple on rows i,i+1,e gives c_{i+1}d_i=0. If c_i≤0≤c_{i+1} for some i, take q_i=−1, all other q_j=1, t=1+|d_{i+1}|. With z=e_{i+1}, s=0 the instance is feasible. Every solution would have z_{i+1}>0 but w_{i+1}>0. If no such cyclic transition exists, all c_i are strictly positive or all strictly negative. The four mixed triples then give d=0, whence w_e>0 forces s=0 and the same contradiction applies for any i. This is the positive-cycle witness in the [file CycleExtension.lean](CycleExtension.lean).

## Alternating cycle

Use coordinates 0,1,2,3 with row weights +1,−1,+1,−1 in that order. Write r=q+cs. The four slacks are

    w0=z1+r0,   w1=−z2+r1,   w2=z3+r2,   w3=−z0+r3.

The exterior slack is w_e=d·z+a s+t. The following is a property of this explicit system, with all eight border coefficients and a real and unrestricted except for the stated hypotheses.

**Border lemma.** Suppose Q₀ holds, a≥0, c0 d0≤0, c2 d2≤0, c0 d3=0 and c2 d1=0. Then c0>0 and c2>0. The inequalities follow from exterior principal pairs and the equalities follow from the vanishing exterior triples for edges 3→0 and 1→2, respectively.

First observe that no complementary core solution can satisfy r0<0, r1>0 and r2>0. Indeed w0≥0 forces z1>0, whence w1=0 forces z2=r1>0, contradicting w2=z3+r2>0. Rotation by two gives the same obstruction for r2<0, r3>0, r0>0.

Use the following two right-hand sides and their feasible points.

| instance | q in the core | t | core feasible z | s |
|---|---|---|---|---|
| A | (−1,1,1,0) | 1+abs(d1) | (0,1,0,0) | 0 |
| B | (1,0,−1,1) | 1+abs(d3) | (0,0,0,1) | 0 |

By Q₀ they have complementary solutions, possibly different. In either solution s>0 because s=0 produces the displayed obstruction. In A, the fourth inequality −z0+c3 s≥0 forces c3≥0. In B, the second inequality −z2+c1 s≥0 forces c1≥0. Now c0≤0≤c2 would preserve A's obstruction for every s≥0, and c2≤0≤c0 would preserve B's. It follows that c0,c2 are both strictly positive or both strictly negative. In the latter case the two pair inequalities give d0,d2≥0 while the two triple equalities give d3=d1=0. Thus in A the exterior slack is strictly positive since t>0 and a≥0, contradicting s>0. This proves the border lemma.

Pivot the core and order its coordinates as (1,0,3,2). Its rows again have weights +1,−1,+1,−1, and its border data are

    c′=(−c0,c3,−c2,c1),    d′=(−d2,d1,−d0,d3),
    a′=a−(d1 c0−d2 c1+d3 c2−d0 c3).

These identities follow directly from the pivot blocks B⁻¹, −B⁻¹c, dᵀB⁻¹, a−dᵀB⁻¹c. In this frame Q₀ still holds, the diagonal and the exterior pairs are nonnegative and the exterior triples vanish. Apply the border lemma first in the original frame and then in this frame. It gives both c0>0 and −c0>0. This excludes the last cycle and proves the order-five claim under the cited published results.

## Sources

- S. Ghosh, *Sign Propagation of Principal Minors in Fully Semimonotone Matrices and Stone’s Conjecture*, v3, 19 October 2026, Lemma 2.4, Theorems 5.6–5.7, Corollaries 5.8 and 5.11. https://arxiv.org/html/2608.22829v3
- G. S. R. Murthy and T. Parthasarathy, *Some Properties of Fully Semimonotone, Q₀-Matrices*, SIAM Journal on Matrix Analysis and Applications 16 (1995), 1268–1286, including Remark 1.5 and Theorems 3.4–3.5. https://doi.org/10.1137/S0895479893253604
- [Positive-cycle proof in Lean](CycleExtension.lean).

## Verification and replay

The mathematical argument above uses the cited literature for PPT invariance, the exclusion through order three, the bound on the smallest negative minor and the 2+2 sign shape. The particular full-core PPT on alternating matrices is also proved directly in Lean. The file `CoreShape.lean` proves the support classification over ℝ. `Alternating.lean` proves the obstruction for all real border coefficients. Its final theorem `StoneFive.alternating_matrix_witness` uses the ordinary matrix-vector product: it produces a real five-vector q with a feasible z and rules out every complementary solution for that q, assuming the actual order-one through order-three minors in the two frames are nonnegative. The existing `CycleExtension.lean` supplies the positive cycle. The translation from arbitrary order-five counterexamples to these two normal forms is written above; the standalone files do not contain an end-to-end formalization of the published theorems.

Replay in a mathlib checkout at `065356127b1dc0016f66b7283ce0ce2c4055aa55` with its matching Lean `v4.35.0-rc2` (Lean commit `11acb17ec6b07a8f9e9173e6845197929540936b`). Set `STONE_DIR` to the absolute path of this directory.

```sh
lake exe cache get Mathlib.Basic.Real.Basic Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Tactic.FinCases Mathlib.Tactic.Push Mathlib.LinearAlgebra.Matrix.Determinant.Basic Mathlib.Algebra.Order.BigOperators.Group.Finset
lake env lean "$STONE_DIR/CoreShape.lean"
lake env lean "$STONE_DIR/CycleExtension.lean"
lake env lean "$STONE_DIR/Alternating.lean"
python3 "$STONE_DIR/check.py"
```

Each of the three Lean runs succeeded. Every printed theorem has precisely the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The independent checker (SymPy 1.14.0) enumerates 4096 graph supports, verifies the two sign forms, and symbolically checks every pivot-minor identity for both normal forms, all exterior pair and consecutive-triple formulas, the reordered alternating pivot blocks and both feasible core points.

The literature search on 28 November 2026 found no subsequent resolution of order five. The argument uses the versioned October v3 paper.

## A general consequence of the core argument

For a matrix having a negative minor, select a valid pivot frame and a negative core of least order m across the full pivot orbit. Every positive-order minor of order below m is nonnegative in every frame of that orbit. The pivot identity therefore makes every nonempty proper principal minor of that core zero. In any order, an invertible matrix with this property is supported on a single directed cycle. To see this, choose a shortest directed cycle in the support. A chord of its vertex set would create a shorter cycle, so the determinant on those vertices is exactly the nonzero signed cycle product. The vertices must be the entire core. This leaves an extension problem with potentially several exterior variables in higher dimensions; the order-five witnesses use a single exterior variable.
