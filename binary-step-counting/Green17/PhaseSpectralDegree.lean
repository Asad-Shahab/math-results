module
public import Green17.TernaryNoiseModes
public import Green17.PhaseCanonicalDistance
public import Green17.ProductPhaseNorm
public import Mathlib.Tactic.Push

/-! Uniform degree tightness for normalized ternary product phases. -/
public section
open scoped BigOperators
namespace Green17

@[expose] noncomputable def ternaryComplexSiteCoeff
    (P : Fin 3 → ℂ) (k : Fin 3) : ℂ :=
  ∑ x, (ternaryNoiseWeight x : ℂ) * P x * (ternaryNoiseScore k x : ℂ)

@[expose] noncomputable def ternaryComplexWordCoeff {n : ℕ}
    (f : (Fin n → Fin 3) → ℂ) (k : Fin n → Fin 3) : ℂ :=
  ∑ x, (tensorWordMass ternaryNoiseWeight x : ℂ) * f x * (ternaryWordScore k x : ℂ)

theorem ternaryComplexWordCoeff_product {n : ℕ} (P : Fin n → Fin 3 → ℂ)
    (k : Fin n → Fin 3) :
    ternaryComplexWordCoeff (fun x => ∏ i, P i (x i)) k =
      ∏ i, ternaryComplexSiteCoeff (P i) (k i) := by
  unfold ternaryComplexWordCoeff ternaryComplexSiteCoeff
  rw [Fintype.prod_sum]
  simp only [tensorWordMass,ternaryWordScore,Complex.ofReal_prod,Finset.prod_mul_distrib]

theorem ternarySite_real_parseval (f : Fin 3 → ℝ) :
    (∑ k, (∑ x, ternaryNoiseWeight x * f x * ternaryNoiseScore k x)^2) =
      ∑ x, ternaryNoiseWeight x * (f x)^2 := by
  calc
    _ = ∑ y, ∑ x, (ternaryNoiseWeight y * f y) *
        (ternaryNoiseWeight x * f x) * ∑ k, ternaryNoiseWeight y *
          (ternaryNoiseScore k x * ternaryNoiseScore k y) * (ternaryNoiseWeight y)⁻¹ := by
      simp only [pow_two, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro k _
      simp [ternaryNoiseWeight]
      ring
    _ = _ := by
      have hc (x y : Fin 3) :
          (∑ k, ternaryNoiseWeight y * (ternaryNoiseScore k x * ternaryNoiseScore k y) *
            (ternaryNoiseWeight y)⁻¹) = (if x = y then 1 else 0) * (ternaryNoiseWeight y)⁻¹ := by
        rw [← Finset.sum_mul,ternaryNoiseScore_complete]
      simp only [hc]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_eq_single y]
      · simp [ternaryNoiseWeight]
        ring
      · intro x _ hxy
        simp [hxy]
      · simp

theorem ternaryComplexSite_normSq_total (P : Fin 3 → ℂ) :
    ∑ k, Complex.normSq (ternaryComplexSiteCoeff P k) =
      ∑ x, ternaryNoiseWeight x * Complex.normSq (P x) := by
  have hRe (k : Fin 3) : (ternaryComplexSiteCoeff P k).re =
      ∑ x, ternaryNoiseWeight x * (P x).re * ternaryNoiseScore k x := by
    change Complex.reAddGroupHom (∑ x : Fin 3, (ternaryNoiseWeight x : ℂ) * P x * (ternaryNoiseScore k x : ℂ)) = _
    rw [map_sum]
    simp [Complex.mul_re]
  have hIm (k : Fin 3) : (ternaryComplexSiteCoeff P k).im =
      ∑ x, ternaryNoiseWeight x * (P x).im * ternaryNoiseScore k x := by
    change Complex.imAddGroupHom (∑ x : Fin 3, (ternaryNoiseWeight x : ℂ) * P x * (ternaryNoiseScore k x : ℂ)) = _
    rw [map_sum]
    simp [Complex.mul_im,Complex.mul_re]
  simp only [Complex.normSq_apply, ← pow_two, hRe,hIm, Finset.sum_add_distrib,
    ternarySite_real_parseval, mul_add]

theorem ternaryComplexSite_active_le (P : Fin 3 → ℂ) (hP : ∀ x, ‖P x‖ = 1) (a : Fin 3) :
    (∑ k, if k ≠ 0 then Complex.normSq (ternaryComplexSiteCoeff P k) else 0) ≤
      ∑ x, ternaryNoiseWeight x * ‖P x - P a‖^2 := by
  let A := ternaryComplexSiteCoeff P 0
  have hA : A = ∑ x, (ternaryNoiseWeight x : ℂ) * P x := by
    simp [A,ternaryComplexSiteCoeff,ternaryNoiseScore]
  have H : ∀ x, Complex.normSq (P x) = 1 := by
    intro x
    rw [← Complex.sq_norm, hP x, one_pow]
  have hn : ∑ x : Fin 3, ternaryNoiseWeight x = 1 := by simp [ternaryNoiseWeight]
  have htotal : ∑ k, Complex.normSq (ternaryComplexSiteCoeff P k) = 1 := by
    simp only [ternaryComplexSite_normSq_total, H, mul_one, hn]
  have hrem : (∑ k, if k ≠ 0 then Complex.normSq (ternaryComplexSiteCoeff P k) else 0) =
      1 - Complex.normSq A := by
    rw [← htotal, ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Fin 3))]
    simp [A, Fin.sum_univ_three]
    ring
  rw [hrem]
  have hs : 0 ≤ Complex.normSq (A - P a) := Complex.normSq_nonneg _
  have hre : A.re = ∑ x, ternaryNoiseWeight x * (P x).re := by
    rw [hA]
    change Complex.reAddGroupHom (∑ x : Fin 3, (ternaryNoiseWeight x : ℂ) * P x) = _
    rw [map_sum]
    simp [Complex.mul_re]
  have him : A.im = ∑ x, ternaryNoiseWeight x * (P x).im := by
    rw [hA]
    change Complex.imAddGroupHom (∑ x : Fin 3, (ternaryNoiseWeight x : ℂ) * P x) = _
    rw [map_sum]
    simp [Complex.mul_im]
  calc
    _ ≤ 1 - Complex.normSq A + Complex.normSq (A - P a) := by linarith only [hs]
    _ = _ := by
      rw [Complex.normSq_sub, H a, Complex.mul_re, Complex.conj_re, Complex.conj_im, hre, him]
      simp only [Complex.sq_norm,Complex.normSq_sub,H,Complex.mul_re,Complex.conj_re,
        Complex.conj_im, mul_sub, mul_add,Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, hn, Fin.sum_univ_three]
      ring

theorem ternaryWordDegree_expectation {n : ℕ} (w : Fin n → Fin 3 → ℝ)
    (hw : ∀ i, ∑ k, w i k = 1) :
    (∑ k : Fin n → Fin 3, (ternaryWordDegree k : ℝ) * ∏ i, w i (k i)) =
      ∑ i, ∑ k, if k ≠ 0 then w i k else 0 := by
  classical
  have hdeg (k : Fin n → Fin 3) :
      (ternaryWordDegree k : ℝ) = ∑ i, if k i ≠ 0 then (1 : ℝ) else 0 := by
    unfold ternaryWordDegree
    rw [Finset.card_eq_sum_ones]
    push_cast
    rw [Finset.sum_filter]
  simp only [hdeg, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  let v (i : Fin n) (k : Fin 3) : ℝ :=
    (if i = j then (if k ≠ 0 then 1 else 0) else 1) * w i k
  have he (k : Fin n → Fin 3) :
      (if k j ≠ 0 then (1 : ℝ) else 0) * ∏ i, w i (k i) = ∏ i, v i (k i) := by
    unfold v
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Fintype.prod_eq_single j]
    · simp
    · intro i hi
      simp [hi]
  simp only [he, ← Fintype.prod_sum]
  rw [Fintype.prod_eq_single j]
  · simp [v, ite_mul]
  · intro i hi
    simp [v,hi,hw i]

/-- The exact ternary Fourier energy in degrees above D is at most the
weighted sum of local squared distances from their anchors, divided by D+1. -/
theorem ternary_product_phase_degree_tail {n : ℕ} (P : Fin n → Fin 3 → ℂ)
    (hP : ∀ i x, ‖P i x‖ = 1) (a : Fin 3) (D : ℕ) :
    (∑ k : Fin n → Fin 3, if D < ternaryWordDegree k then
      Complex.normSq (ternaryComplexWordCoeff (fun x => ∏ i, P i (x i)) k) else 0) ≤
      (∑ i, ∑ x, ternaryNoiseWeight x * ‖P i x - P i a‖^2) / ((D : ℝ)+1) := by
  classical
  let w (i : Fin n) (k : Fin 3) := Complex.normSq (ternaryComplexSiteCoeff (P i) k)
  have hw (i : Fin n) : ∑ k, w i k = 1 := by
    unfold w
    rw [ternaryComplexSite_normSq_total]
    simp [← Complex.sq_norm, hP, ternaryNoiseWeight]
  have hc (k : Fin n → Fin 3) :
      Complex.normSq (ternaryComplexWordCoeff (fun x => ∏ i, P i (x i)) k) =
        ∏ i, w i (k i) := by
    rw [ternaryComplexWordCoeff_product]
    exact map_prod Complex.normSq _ _
  refine (le_div_iff₀ (by positivity : 0 < (D : ℝ)+1)).mpr ?_
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ k : Fin n → Fin 3, (ternaryWordDegree k : ℝ) * ∏ i, w i (k i) := by
      apply Finset.sum_le_sum
      intro k _
      have hn : 0 ≤ ∏ i, w i (k i) := Finset.prod_nonneg fun _ _ => Complex.normSq_nonneg _
      rw [hc]
      split_ifs with hk
      · rw [mul_comm]
        apply mul_le_mul_of_nonneg_right _ hn
        exact_mod_cast (Nat.succ_le_of_lt hk)
      · rw [zero_mul]
        positivity
    _ = _ := ternaryWordDegree_expectation w hw
    _ ≤ _ := Finset.sum_le_sum fun i _ => ternaryComplexSite_active_le (P i) (hP i) a

#print axioms ternary_product_phase_degree_tail
/-- Anchored additive-circle phases have a dimension-independent spectral tail
in the genuine ternary Fourier basis (not merely an abstract Boolean support basis). -/
theorem ternary_circle_phase_degree_tail {n : ℕ} (A : Fin n → Fin 3 → AddCircle (1 : ℝ))
    (a : Fin 3) (ha : ∀ i, A i a = 0) (D : ℕ) :
    (∑ k : Fin n → Fin 3, if D < ternaryWordDegree k then
      Complex.normSq (ternaryComplexWordCoeff
        (fun x => ∏ i, (AddCircle.toCircle (A i (x i)) : ℂ)) k) else 0) ≤
      ((2*Real.pi)^2 * ∑ i, ∑ x, ternaryNoiseWeight x * ‖A i x‖^2) / ((D : ℝ)+1) := by
  refine (ternary_product_phase_degree_tail (fun i x => (AddCircle.toCircle (A i x) : ℂ))
      (fun _ _ => Circle.norm_coe _) a D).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [Finset.mul_sum,ha]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro x _
  have h := pow_le_pow_left₀ (norm_nonneg _) (unit_circle_chord_le_two_pi_norm (A i x)) 2
  have hw : 0 ≤ ternaryNoiseWeight x := by norm_num [ternaryNoiseWeight]
  have hzero : (AddCircle.toCircle (0 : AddCircle (1 : ℝ)) : ℂ) = 1 := by
    change (AddCircle.toCircle ((0 : ℝ) : AddCircle (1 : ℝ)) : ℂ) = 1
    rw [AddCircle.toCircle_apply_mk,Circle.coe_exp]
    simp
  simp only [hzero]
  rw [← mul_left_comm, ← mul_pow]
  exact mul_le_mul_of_nonneg_left h hw

#print axioms ternary_circle_phase_degree_tail
end Green17
