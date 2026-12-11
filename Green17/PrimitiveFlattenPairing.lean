module
public import Green17.PrimitivePair
public import Green17.TensorSymmetrization

/-! Symmetric tensor pairings detect every ordered flattening. -/
public section
open scoped BigOperators Matrix.Norms.L2Operator RealInnerProductSpace
namespace Green17.SymmetricChaos
open HermiteProduct Matrix WithLp
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

@[expose] noncomputable def wordPairing {d : ℕ} (A B : (Fin d → ι) → ℝ) : ℝ :=
  ∑ z, A z * B z

omit [DecidableEq ι] in
theorem wordPairing_symmetrize_right {d : ℕ} {A : (Fin d → ι) → ℝ} (hA : Symmetric A)
    (B : (Fin d → ι) → ℝ) :
    wordPairing A (symmetrize B) = wordPairing A B := by
  unfold wordPairing symmetrize
  calc
    _ = (d.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin d), ∑ z : Fin d → ι,
          A (z ∘ σ) * B (z ∘ σ) := by
      have h (z : Fin d → ι) (σ : Equiv.Perm (Fin d)) : A (z ∘ σ) = A z := hA z σ
      simp_rw [h]
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro σ _
      ring
    _ = _ := by
      simp_rw [sum_wordPerm (fun z => A z * B z)]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
      rw [inv_mul_cancel_left₀ (by positivity : (d.factorial : ℝ) ≠ 0)]

omit [DecidableEq ι] in
/-- The same pairing, regrouped into the two independent ordered blocks. -/
theorem wordPairing_appendTensor_eq_flatten {p q : ℕ} (A : (Fin (p+q) → ι) → ℝ)
    (B : (Fin p → ι) → ℝ) (C : (Fin q → ι) → ℝ) :
    wordPairing A (appendTensor B C) =
      ∑ u : Fin p → ι, ∑ v : Fin q → ι, flatten A u v * (B u * C v) := by
  unfold wordPairing
  rw [← Fintype.sum_prod_type (fun z : (Fin p → ι) × (Fin q → ι) => flatten A z.1 z.2 * (B z.1 * C z.2))]
  apply Fintype.sum_equiv (appendWordEquiv (ι := ι) (d := p) (e := q)).symm
  intro z
  unfold appendTensor flatten
  rw [show appendWord (appendWordEquiv.symm z).1 (appendWordEquiv.symm z).2 =
    appendWordEquiv (appendWordEquiv.symm z) from rfl,Equiv.apply_symm_apply]

omit [DecidableEq ι] in
theorem wordPairing_symmetrize_appendTensor_eq_flatten {p q : ℕ}
    {A : (Fin (p+q) → ι) → ℝ} (hA : Symmetric A)
    (B : (Fin p → ι) → ℝ) (C : (Fin q → ι) → ℝ) :
    wordPairing A (symmetrize (appendTensor B C)) =
      ∑ u : Fin p → ι, ∑ v : Fin q → ι, flatten A u v * (B u * C v) := by
  rw [wordPairing_symmetrize_right hA,wordPairing_appendTensor_eq_flatten]

omit [DecidableEq ι] in
theorem wordPairing_appendTensor_eq_inner {p q : ℕ}
    (A : (Fin (p+q) → ι) → ℝ) (B : (Fin p → ι) → ℝ) (C : (Fin q → ι) → ℝ) :
    wordPairing A (appendTensor B C) =
      ⟪toLp 2 B,toLp 2 ((flatten A) *ᵥ C)⟫ := by
  rw [wordPairing_appendTensor_eq_flatten,PiLp.inner_apply]
  simp only [Matrix.mulVec,dotProduct,Real.inner_apply]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  ring

omit [DecidableEq ι] in
theorem wordNorm_eq_toLp_norm {d : ℕ} (A : (Fin d → ι) → ℝ) :
    wordNorm A = ‖toLp 2 A‖ := by
  have hs : (wordNorm A)^2 = ‖toLp 2 A‖^2 := by
    rw [wordNorm_sq]
    simp [PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs]
  nlinarith [show 0 ≤ wordNorm A from Real.sqrt_nonneg _,norm_nonneg (toLp 2 A)]

/-- Riesz converse: bounding every symmetrized product pairing bounds the
operator norm of the flattening by the very same constant. -/
theorem flatten_opNorm_le_of_symmetrized_pairings {p q : ℕ}
    {A : (Fin (p+q) → ι) → ℝ} (hA : Symmetric A) (c : ℝ) (hc : 0 ≤ c)
    (H : ∀ (B : (Fin p → ι) → ℝ) (C : (Fin q → ι) → ℝ),
      |wordPairing A (symmetrize (appendTensor B C))| ≤ c * wordNorm B * wordNorm C) :
    ‖flatten A‖ ≤ c := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro x
  obtain ⟨C,rfl⟩ := (WithLp.equiv 2 ((Fin q → ι) → ℝ)).symm.surjective x
  let B := (flatten A) *ᵥ C
  change ‖toLp 2 B‖ ≤ c * ‖toLp 2 C‖
  have h := H B C
  rw [wordPairing_symmetrize_right hA,wordPairing_appendTensor_eq_inner] at h
  change |⟪toLp 2 B,toLp 2 B⟫| ≤ _ at h
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _),wordNorm_eq_toLp_norm,
    wordNorm_eq_toLp_norm] at h
  by_cases hz : ‖toLp 2 B‖ = 0
  · rw [hz]
    positivity
  · have hp : 0 < ‖toLp 2 B‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    apply (mul_le_mul_iff_left₀ hp).mp
    nlinarith only [h]

omit [Fintype ι] [DecidableEq ι] in
theorem appendWord_blockPerm {p q : ℕ} (u : Fin p → ι) (v : Fin q → ι)
    (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin q)) :
    appendWord (u ∘ σ) (v ∘ τ) = appendWord u v ∘
      ((finSumFinEquiv.symm.trans (Equiv.sumCongr σ τ)).trans finSumFinEquiv) := by
  funext i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
  cases j <;> simp [appendWord,Equiv.sumCongr_apply]

omit [Fintype ι] [DecidableEq ι] in
theorem flatten_blockSymmetric {p q : ℕ} {A : (Fin (p+q) → ι) → ℝ}
    (hA : Symmetric A) (u : Fin p → ι) (v : Fin q → ι)
    (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin q)) :
    flatten A (u ∘ σ) (v ∘ τ) = flatten A u v := by
  unfold flatten
  rw [appendWord_blockPerm]
  apply hA

omit [DecidableEq ι] in
theorem wordPairing_appendTensor_symmetrize_blocks {p q : ℕ}
    {A : (Fin (p+q) → ι) → ℝ} (hA : Symmetric A)
    (B : (Fin p → ι) → ℝ) (C : (Fin q → ι) → ℝ) :
    wordPairing A (appendTensor (symmetrize B) (symmetrize C)) =
      wordPairing A (appendTensor B C) := by
  simp only [wordPairing_appendTensor_eq_flatten]
  calc
    _ = ∑ u, symmetrize B u * ∑ v, flatten A u v * symmetrize C v := by
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      ring
    _ = ∑ u, symmetrize B u * ∑ v, flatten A u v * C v := by
      apply Finset.sum_congr rfl
      intro u _
      congr 1
      apply wordPairing_symmetrize_right
      intro v τ
      have H := flatten_blockSymmetric hA u v (Equiv.refl _) τ
      simpa only [Equiv.refl_apply,Equiv.coe_refl,Function.comp_id] using H
    _ = ∑ v, C v * ∑ u, flatten A u v * symmetrize B u := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro u _
      ring
    _ = ∑ v, C v * ∑ u, flatten A u v * B u := by
      apply Finset.sum_congr rfl
      intro v _
      congr 1
      apply wordPairing_symmetrize_right
      intro u σ
      have H := flatten_blockSymmetric hA u v σ (Equiv.refl _)
      simpa only [Equiv.refl_apply,Equiv.coe_refl,Function.comp_id] using H
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      ring

/-- For symmetric A it suffices to test only symmetric lower-order inputs. -/
theorem flatten_opNorm_le_of_symmetric_tests {p q : ℕ}
    {A : (Fin (p+q) → ι) → ℝ} (hA : Symmetric A) (c : ℝ) (hc : 0 ≤ c)
    (H : ∀ (B : (Fin p → ι) → ℝ) (C : (Fin q → ι) → ℝ), Symmetric B → Symmetric C →
      |wordPairing A (symmetrize (appendTensor B C))| ≤ c * wordNorm B * wordNorm C) :
    ‖flatten A‖ ≤ c := by
  apply flatten_opNorm_le_of_symmetrized_pairings hA c hc
  intro B C
  have h := H (symmetrize B) (symmetrize C) (symmetric_symmetrize _) (symmetric_symmetrize _)
  rw [wordPairing_symmetrize_right hA,wordPairing_appendTensor_symmetrize_blocks hA,
    ← wordPairing_symmetrize_right hA] at h
  refine h.trans (mul_le_mul (mul_le_mul_of_nonneg_left (wordNorm_symmetrize_le B) hc)
    (wordNorm_symmetrize_le C) (Real.sqrt_nonneg _) ?_)
  exact mul_nonneg hc (Real.sqrt_nonneg _)

/-- The coefficient correspondence in the actual Gaussian chaos Hilbert space
has exactly the factorial scale. -/
theorem inner_chaosL2_appendTensor_eq_flatten {p q : ℕ}
    {A : (Fin (p+q) → ι) → ℝ} (hA : Symmetric A)
    (B : (Fin p → ι) → ℝ) (C : (Fin q → ι) → ℝ) :
    ⟪chaosL2 A,chaosL2 (appendTensor B C)⟫ =
      ((p+q).factorial : ℝ) * ∑ u : Fin p → ι, ∑ v : Fin q → ι, flatten A u v * (B u*C v) := by
  let T := symmetrize (appendTensor B C)
  rw [← chaosL2_symmetrize (appendTensor B C),MeasureTheory.L2.inner_def]
  have hInt : (∫ x, ⟪chaosL2 A x,chaosL2 T x⟫ ∂std ι) = ∫ x, chaos A x * chaos T x ∂std ι := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards [(memLp_chaos A).coeFn_toLp,(memLp_chaos T).coeFn_toLp] with x hAx hTx
    simp only [chaosL2,hAx,hTx,Real.inner_apply]
  rw [hInt,integral_chaos_mul_symmetric hA (symmetric_symmetrize _)]
  congr 1
  exact wordPairing_symmetrize_appendTensor_eq_flatten hA B C

#print axioms inner_chaosL2_appendTensor_eq_flatten
#print axioms flatten_opNorm_le_of_symmetric_tests
#print axioms wordPairing_symmetrize_appendTensor_eq_flatten
#print axioms flatten_opNorm_le_of_symmetrized_pairings
end Green17.SymmetricChaos
