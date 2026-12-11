module
public import Green17.RoleTensorPower
public import Green17.PrimitiveWickRecurrence

public section
open Filter Matrix
open scoped BigOperators Topology Matrix.Norms.L2Operator
namespace Green17.SymmetricChaos

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- A slotwise role map acts on the two sides of any standard flattening. -/
theorem flatten_wordTensor_mulVec (M : Matrix B A ℝ) {p r : ℕ}
    (a : (Fin (p+r) → A) → ℝ) :
    flatten (p := p) (r := r) (wordTensor M (p+r) *ᵥ a) =
      wordTensor M p * flatten (p := p) (r := r) a * (wordTensor M r)ᵀ := by
  ext u v
  change (wordTensor M (p+r) *ᵥ a) (appendWord u v) = _
  simp only [Matrix.mulVec, dotProduct]
  rw [← (Fintype.sum_equiv appendWordEquiv
    (fun yz : (Fin p → A) × (Fin r → A) =>
      wordTensor M (p+r) (appendWord u v) (appendWordEquiv yz) * a (appendWordEquiv yz))
    (fun z => wordTensor M (p+r) (appendWord u v) z * a z) (fun _ => rfl))]
  rw [Fintype.sum_prod_type]
  change (∑ y : Fin p → A, ∑ z : Fin r → A,
      wordTensor M (p+r) (appendWordEquiv (u,v)) (appendWordEquiv (y,z)) *
        a (appendWordEquiv (y,z))) = _
  simp_rw [wordTensor_append]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro y _
  change wordTensor M p u y * wordTensor M r v z * a (appendWord y z) =
    wordTensor M p u y * a (appendWord y z) * wordTensor M r v z
  ring

theorem norm_flatten_wordTensor_mulVec (M : Matrix B A ℝ) {p r : ℕ}
    (a : (Fin (p+r) → A) → ℝ) :
    ‖flatten (p := p) (r := r) (wordTensor M (p+r) *ᵥ a)‖ ≤
      ‖M‖^p * ‖flatten (p := p) (r := r) a‖ * ‖Mᵀ‖^r := by
  rw [flatten_wordTensor_mulVec M, wordTensor_transpose]
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  apply mul_le_mul
  · exact (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right (opNorm_wordTensor_le M p) (norm_nonneg _))
  · exact opNorm_wordTensor_le Mᵀ r
  · exact norm_nonneg _
  · positivity

/-- Uniformly bounded coordinate map and transpose preserve the small
flattenings needed in the primitive Wick recurrence. -/
theorem tendsto_flatten_wordTensor_mulVec
    {S : Type*} {l : Filter S} {α β : S → Type*}
    [∀ s, Fintype (α s)] [∀ s, DecidableEq (α s)]
    [∀ s, Fintype (β s)] [∀ s, DecidableEq (β s)]
    {p r : ℕ} (M : ∀ s, Matrix (β s) (α s) ℝ)
    (a : ∀ s, (Fin (p+r) → α s) → ℝ)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hM : ∀ᶠ s in l, ‖M s‖ ≤ C ∧ ‖(M s)ᵀ‖ ≤ D)
    (ha : Tendsto (fun s => ‖flatten (p := p) (r := r) (a s)‖) l (𝓝 0)) :
    Tendsto (fun s => ‖flatten (p := p) (r := r) (wordTensor (M s) (p+r) *ᵥ a s)‖)
      l (𝓝 0) := by
  have h := ((ha.const_mul (C^p)).mul_const (D^r))
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa only [mul_zero, zero_mul] using h)
  filter_upwards [hM] with s hs
  apply (norm_flatten_wordTensor_mulVec (M s) (a s)).trans
  exact mul_le_mul
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hs.1 p) (norm_nonneg _))
    (pow_le_pow_left₀ (norm_nonneg _) hs.2 r) (by positivity) (by positivity)

theorem wordTensor_mul {C : Type*} [Fintype C] [DecidableEq C]
    (M : Matrix C B ℝ) (N : Matrix B A ℝ) (d : ℕ) :
    wordTensor (M*N) d = wordTensor M d * wordTensor N d := by
  ext u w
  change (∏ j, ∑ v, M (u j) v * N v (w j)) =
    ∑ v : Fin d → B, wordTensor M d u v * wordTensor N d v w
  rw [Fintype.prod_sum]
  simp only [wordTensor, Finset.prod_mul_distrib]

theorem wordTensor_one (d : ℕ) :
    wordTensor (1 : Matrix A A ℝ) d = (1 : Matrix (Fin d → A) (Fin d → A) ℝ) := by
  classical
  ext u v
  simp only [wordTensor, Matrix.one_apply]
  by_cases h : u = v
  · subst v
    simp
  · obtain ⟨j,hj⟩ : ∃ j, u j ≠ v j := by
      by_contra! ht
      exact h (funext ht)
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

/-- The cross-role pairing at degree d is the dth tensor of the one-slot
overlap matrix. -/
theorem wordTensor_pairing {C : Type*} [Fintype C] [DecidableEq C]
    (M : Matrix C A ℝ) (N : Matrix C B ℝ) (d : ℕ)
    (a : (Fin d → A) → ℝ) (b : (Fin d → B) → ℝ) :
    (wordTensor M d *ᵥ a) ⬝ᵥ (wordTensor N d *ᵥ b) =
      a ⬝ᵥ (wordTensor (Mᵀ*N) d *ᵥ b) := by
  rw [dotProduct_comm (wordTensor M d *ᵥ a) (wordTensor N d *ᵥ b)]
  rw [← dotProduct_transpose_mulVec (wordTensor M d) a (wordTensor N d *ᵥ b)]
  rw [wordTensor_transpose, mulVec_mulVec, ← wordTensor_mul]

theorem wordNorm_wordTensor_mulVec_le (M : Matrix B A ℝ) (d : ℕ)
    (a : (Fin d → A) → ℝ) :
    wordNorm (wordTensor M d *ᵥ a) ≤ ‖M‖^d * wordNorm a := by
  have h := Green17.Flattening.sum_mulVec_sq_le (wordTensor M d) a
  refine (Real.sqrt_le_sqrt h).trans ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_right (opNorm_wordTensor_le M d) (Real.sqrt_nonneg _)

theorem wordNorm_wordTensor_mulVec_isometry (M : Matrix B A ℝ) (d : ℕ)
    (a : (Fin d → A) → ℝ) (hM : Mᵀ*M = 1) :
    wordNorm (wordTensor M d *ᵥ a) = wordNorm a := by
  have h := wordTensor_pairing M M d a a
  rw [hM, wordTensor_one, Matrix.one_mulVec] at h
  unfold wordNorm
  apply congrArg Real.sqrt
  simpa only [dotProduct, ← pow_two] using h

#print axioms wordNorm_wordTensor_mulVec_isometry
#print axioms wordTensor_pairing
#print axioms flatten_wordTensor_mulVec
#print axioms tendsto_flatten_wordTensor_mulVec
end Green17.SymmetricChaos
