module
public import Green17.CanonicalPrimitiveStep

public section
open Filter WithLp
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos

variable {I J : Type*} [Fintype J] [DecidableEq J]
variable (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]

/-- The canonical Wick step remains valid when finite covariances are
replaced by their actual limits, so its coefficients no longer vary. -/
theorem canonical_primitive_wick_step_limit
    (U : Ultrafilter I) {q d : ℕ} (hd : 0 < d)
    (tag : Fin (q+d) → J) (D : J → ℕ) (enum : ∀ j, Fin (D j) ≃ {x // tag x = j})
    (A : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) d))
    (hA : HilbertUltra.familyClass _ U A ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U d))ᗮ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ) :
    let a := fun i => (A.val i).val.ofLp
    let b := fun i j => ((B j).val i).val.ofLp
    Tendsto (fun i =>
      ‖(∑ r : Fin (min d (q+d)+1), productTermL2 (a i)
          (symmetrize (literalTensorOfArrays tag D enum (b i))) r) -
        (canonicalWickL2 (wickFreshDegrees d D) (wickFreshArrays (a i) D (b i)) +
          ∑ j : EqualGrade tag, primitiveCovarianceLimit ιs U (oldDegree_eq_matched tag D enum j)
            A (B j.val) • canonicalWickL2 (fun k : {k // k ≠ j.val} => D k.val)
              (fun k => b i k.val))‖) (U : Filter I) (𝓝 0) := by
  dsimp only
  let c : EqualGrade tag → I → ℝ := fun j =>
    primitiveCovarianceEval ιs (oldDegree_eq_matched tag D enum j) A (B j.val)
  let L : EqualGrade tag → ℝ := fun j =>
    primitiveCovarianceLimit ιs U (oldDegree_eq_matched tag D enum j) A (B j.val)
  let R (i : I) (j : EqualGrade tag) :=
    canonicalWickL2 (fun k : {k // k ≠ j.val} => D k.val)
      (fun k => ((B k.val).val i).val.ofLp)
  choose C hC using (fun j => (B j).property)
  have hR (j : EqualGrade tag) :
      ∃ K : ℝ, ∀ i, ‖R i j‖ ≤ K := by
    refine ⟨Real.sqrt ((WickTotalSlots (fun k : {k // k ≠ j.val} => D k.val)).factorial : ℝ) *
      ∏ k : {k // k ≠ j.val}, C k.val, fun i => ?_⟩
    apply norm_canonicalWickL2_le
    intro k
    rw [wordNorm_eq_toLp_norm]
    exact hC k.val i
  have hsmall (j : EqualGrade tag) : Tendsto
      (fun i => ‖(c j i - L j) • R i j‖) (U : Filter I) (𝓝 0) := by
    obtain ⟨K,hK⟩ := hR j
    have hcv : Tendsto (c j) (U : Filter I) (𝓝 (L j)) :=
      primitiveCovarianceEval_tendsto ιs U (oldDegree_eq_matched tag D enum j) A (B j.val)
    have hu : Tendsto (fun i => ‖c j i - L j‖ * K) (U : Filter I) (𝓝 0) := by
      simpa only [sub_self, norm_zero, zero_mul] using ((hcv.sub_const (L j)).norm).mul_const K
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (Filter.Eventually.of_forall fun i => ?_) hu
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hK i) (norm_nonneg _)
  have hs : Tendsto (fun i => ∑ j, ‖(c j i - L j) • R i j‖) (U : Filter I) (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun j _ => hsmall j)
  have h := canonical_primitive_wick_step ιs U hd tag D enum A hA B hB
  have hh := h.add hs
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa only [zero_add] using hh)
  exact Filter.Eventually.of_forall fun i => by
    let X := ∑ r : Fin (min d (q+d)+1), productTermL2 (A.val i).val.ofLp
      (symmetrize (literalTensorOfArrays tag D enum (fun j => ((B j).val i).val.ofLp))) r
    let T := canonicalWickL2 (wickFreshDegrees d D)
      (wickFreshArrays (A.val i).val.ofLp D (fun j => ((B j).val i).val.ofLp))
    change ‖X - (T + ∑ j, L j • R i j)‖ ≤
      ‖X - (T + ∑ j, c j i • R i j)‖ + ∑ j, ‖(c j i - L j) • R i j‖
    have he : X - (T + ∑ j, L j • R i j) =
        (X - (T + ∑ j, c j i • R i j)) + ∑ j, (c j i - L j) • R i j := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      abel
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)

#print axioms canonical_primitive_wick_step_limit
end Green17.SymmetricChaos
