module

public import Green17.BernoulliDegree
public import Green17.LocalDeficit
public import Mathlib.Basic.Complex.BigOperators

/-! Weighted finite variance and square masses for the support modes of a product phase. -/

public section

open scoped BigOperators

namespace Green17

/-- The finite local weighted mean of the phase. -/
noncomputable def localPhaseMean {S : Type*} (s : Finset S) (w : S → ℝ) (z : S → ℂ) : ℂ :=
  ∑ x ∈ s, (w x : ℂ) * z x

private theorem norm_sub_sq_eq (a b : ℂ) :
    ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (a.re * b.re + a.im * b.im) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

/-- The centered and constant parts of a unit phase have squared masses that sum to one. -/
theorem unit_phase_variance_at {S : Type*} (s : Finset S) (w : S → ℝ) (z : S → ℂ)
    (hw : ∑ x ∈ s, w x = 1) (hz : ∀ x ∈ s, ‖z x‖ = 1) (c : ℂ) :
    ∑ x ∈ s, w x * ‖z x - c‖ ^ 2 =
      1 - ‖localPhaseMean s w z‖ ^ 2 + ‖localPhaseMean s w z - c‖ ^ 2 := by
  let m := localPhaseMean s w z
  have hr : m.re = ∑ x ∈ s, w x * (z x).re := by
    simp [m, localPhaseMean, Complex.re_sum, Complex.mul_re]
  have hi : m.im = ∑ x ∈ s, w x * (z x).im := by
    simp [m, localPhaseMean, Complex.im_sum, Complex.mul_im]
  have hconst : ∑ x ∈ s, w x * (1 + ‖c‖ ^ 2) = 1 + ‖c‖ ^ 2 := by
    rw [← Finset.sum_mul, hw, one_mul]
  have hcross : ∑ x ∈ s, w x * (2 * ((z x).re * c.re + (z x).im * c.im)) =
      2 * (m.re * c.re + m.im * c.im) := by
    have hpt (x : S) : w x * (2 * ((z x).re * c.re + (z x).im * c.im)) =
        2 * ((w x * (z x).re) * c.re + (w x * (z x).im) * c.im) := by ring
    simp only [hpt]
    rw [hr, hi, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  rw [show localPhaseMean s w z = m by rfl, norm_sub_sq_eq m c]
  calc
    _ = ∑ x ∈ s, (w x * (1 + ‖c‖ ^ 2) -
        w x * (2 * ((z x).re * c.re + (z x).im * c.im))) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [norm_sub_sq_eq, hz x hx, one_pow, mul_sub]
    _ = _ := by
      rw [Finset.sum_sub_distrib, hconst, hcross]
      ring

theorem unit_phase_centered_mass {S : Type*} (s : Finset S) (w : S → ℝ) (z : S → ℂ)
    (hw : ∑ x ∈ s, w x = 1) (hz : ∀ x ∈ s, ‖z x‖ = 1) :
    ∑ x ∈ s, w x * ‖z x - localPhaseMean s w z‖ ^ 2 = 1 - ‖localPhaseMean s w z‖ ^ 2 := by
  simpa using unit_phase_variance_at s w z hw hz (localPhaseMean s w z)


/-- Select the constant or centered contribution in each coordinate. -/
@[expose] noncomputable def localPhaseMode {I S : Type*}
    (s : Finset S) (w : I → S → ℝ) (z : I → S → ℂ)
    (i : I) (b : Bool) (x : S) : ℂ :=
  if b then z i x - localPhaseMean s (w i) (z i) else localPhaseMean s (w i) (z i)

/-- An Efron–Stein tensor component of a rank-one product of unit phases. -/
@[expose] noncomputable def tensorPhaseMode {I S : Type*} [Fintype I]
    (s : Finset S) (w : I → S → ℝ) (z : I → S → ℂ)
    (u : I → Bool) (x : I → S) : ℂ :=
  ∏ i, localPhaseMode s w z i (u i) (x i)

/-- The exact squared mass of a rank-one phase's support component is the
probability of that support pattern in the corresponding Bernoulli product. -/
theorem tensorPhaseMode_sqMass {I S : Type*} [Fintype I] [DecidableEq I]
    (s : Finset S) (w : I → S → ℝ) (z : I → S → ℂ)
    (h_sum : ∀ i, ∑ x ∈ s, w i x = 1) (h_unit : ∀ i x, x ∈ s → ‖z i x‖ = 1)
    (u : I → Bool) :
    ∑ x ∈ Fintype.piFinset (fun _ : I => s),
      (∏ i, w i (x i)) * ‖tensorPhaseMode s w z u x‖ ^ 2 =
      bernoulliWeight (fun i => 1 - ‖localPhaseMean s (w i) (z i)‖ ^ 2) u := by
  have hf (x : I → S) : (∏ i, w i (x i)) * ‖tensorPhaseMode s w z u x‖ ^ 2 =
      ∏ i, w i (x i) * ‖localPhaseMode s w z i (u i) (x i)‖ ^ 2 := by
    rw [tensorPhaseMode, Complex.norm_prod, ← Finset.prod_pow, Finset.prod_mul_distrib]
  simp only [hf]
  rw [Finset.sum_prod_piFinset (ι := I) s
    (fun i x => w i x * ‖localPhaseMode s w z i (u i) x‖ ^ 2)]
  unfold bernoulliWeight
  apply Finset.prod_congr rfl
  intro i _
  cases h : u i
  · simp [localPhaseMode, bernoulliAtom, ← Finset.sum_mul, h_sum]
  · simpa [localPhaseMode, bernoulliAtom, h] using
      unit_phase_centered_mass s (w i) (z i) (h_sum i) (h_unit i)


/-- Expanding the constant plus centered terms recovers the original product. -/
theorem tensorPhaseMode_sum {I S : Type*} [Fintype I] [DecidableEq I]
    (s : Finset S) (w : I → S → ℝ) (z : I → S → ℂ) (x : I → S) :
    ∑ u : I → Bool, tensorPhaseMode s w z u x = ∏ i, z i (x i) := by
  unfold tensorPhaseMode
  rw [← Fintype.prod_sum (fun (i : I) (b : Bool) => localPhaseMode s w z i b (x i))]
  apply Finset.prod_congr rfl
  intro i _
  simp [localPhaseMode]

/-- A centered mode has exactly zero weighted mean in its coordinate. -/
theorem weighted_local_centered_zero {S : Type*}
    (s : Finset S) (w : S → ℝ) (z : S → ℂ) (hs : ∑ j ∈ s, w j = 1) :
    ∑ j ∈ s, (w j : ℂ) * (z j - localPhaseMean s w z) = 0 := by
  have hc : ∑ j ∈ s, (w j : ℂ) = 1 := by exact_mod_cast hs
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hc, one_mul]
  exact sub_self _

/-- Product phase modes with different supports are orthogonal under the finite
weighted product inner product. -/
theorem tensorPhaseMode_orthogonal {I S : Type*} [Fintype I] [DecidableEq I]
    (s : Finset S) (w : I → S → ℝ) (z : I → S → ℂ)
    (hs : ∀ i, ∑ x ∈ s, w i x = 1)
    (u v : I → Bool) (huv : u ≠ v) :
    ∑ x ∈ Fintype.piFinset (fun _ : I => s),
      (∏ i, (w i (x i) : ℂ)) *
        (tensorPhaseMode s w z u x * star (tensorPhaseMode s w z v x)) = 0 := by
  classical
  have hf (x : I → S) :
      (∏ i, (w i (x i) : ℂ)) *
          (tensorPhaseMode s w z u x * star (tensorPhaseMode s w z v x)) =
        ∏ i, (w i (x i) : ℂ) *
          (localPhaseMode s w z i (u i) (x i) * star (localPhaseMode s w z i (v i) (x i))) := by
    simp only [tensorPhaseMode, star_prod, Finset.prod_mul_distrib]
  simp only [hf]
  rw [Finset.sum_prod_piFinset (ι := I) s
    (fun i x => (w i x : ℂ) *
      (localPhaseMode s w z i (u i) x * star (localPhaseMode s w z i (v i) x)))]
  obtain ⟨j, hj⟩ : ∃ j, u j ≠ v j := by
    by_contra! h
    exact huv (funext h)
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  let m := localPhaseMean s (w j) (z j)
  have h := weighted_local_centered_zero s (w j) (z j) (hs j)
  change ∑ x ∈ s, (w j x : ℂ) * (z j x - m) = 0 at h
  have hstar : ∑ x ∈ s, (w j x : ℂ) * star (z j x - m) = 0 := by
    have h' := congrArg star h
    simpa [star_sum, star_mul, mul_comm] using h'
  cases hu : u j <;> cases hv : v j
  · exact (hj (hu.trans hv.symm)).elim
  · simp only [localPhaseMode, Bool.false_eq_true, ite_false, ite_true]
    change ∑ x ∈ s, (w j x : ℂ) * (m * star (z j x - m)) = 0
    have he (x : S) : (w j x : ℂ) * (m * star (z j x - m)) =
        m * ((w j x : ℂ) * star (z j x - m)) := by ring
    simp only [he, ← Finset.mul_sum, hstar, mul_zero]
  · simp only [localPhaseMode, Bool.false_eq_true, ite_false, ite_true]
    change ∑ x ∈ s, (w j x : ℂ) * ((z j x - m) * star m) = 0
    simp only [← mul_assoc, ← Finset.sum_mul, h, zero_mul]
  · exact (hj (hu.trans hv.symm)).elim


/-- The chord of a unit-circle phase is at most 2π times its geodesic distance. -/
theorem unit_circle_chord_le_two_pi_norm (x : AddCircle (1 : ℝ)) :
    ‖(AddCircle.toCircle x : ℂ) - 1‖ ≤ (2 * Real.pi) * ‖x‖ := by
  obtain ⟨a⟩ := x
  change ‖(AddCircle.toCircle (a : AddCircle (1 : ℝ)) : ℂ) - 1‖ ≤
    (2 * Real.pi) * ‖(a : AddCircle (1 : ℝ))‖
  let b : ℝ := a - (round a : ℝ)
  have hb : (b : AddCircle (1 : ℝ)) = a := by simp [b]
  have hnorm : ‖(a : AddCircle (1 : ℝ))‖ = |b| := by
    simp only [b, AddCircle.norm_eq, inv_one, one_mul, mul_one]
  rw [hnorm, ← hb, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  have hex : Complex.exp (↑(2 * Real.pi / 1 * b) * Complex.I) =
      Complex.exp (Complex.I * (↑(2 * Real.pi * b) : ℂ)) := by
    simp [div_one, mul_comm]
  rw [hex]
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * b)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)] at h
  exact h

/-- The one-coordinate active-degree probability is bounded by scalar phase energy. -/
theorem local_phase_active_mass_le_energy {S : Type*} (s : Finset S) (w : S → ℝ)
    (a : S → AddCircle (1 : ℝ))
    (hw : ∀ j ∈ s, 0 ≤ w j) (hs : ∑ j ∈ s, w j = 1) :
    1 - ‖localPhaseMean s w (fun j => (AddCircle.toCircle (a j) : ℂ))‖ ^ 2 ≤
      (2 * Real.pi) ^ 2 * ∑ j ∈ s, w j * ‖a j‖ ^ 2 := by
  let z : S → ℂ := fun j => (AddCircle.toCircle (a j) : ℂ)
  have hvar := unit_phase_variance_at s w z hs (fun j _ => Circle.norm_coe _) 1
  calc
    _ ≤ ∑ j ∈ s, w j * ‖z j - 1‖ ^ 2 := by linarith [sq_nonneg ‖localPhaseMean s w z - 1‖]
    _ ≤ ∑ j ∈ s, w j * ((2 * Real.pi) ^ 2 * ‖a j‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_left _ (hw j hj)
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (unit_circle_chord_le_two_pi_norm (a j)) 2
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- The weighted mean of unit complex numbers has norm at most one. -/
theorem norm_localPhaseMean_le_one {S : Type*} (s : Finset S) (w : S → ℝ) (z : S → ℂ)
    (hw : ∀ j ∈ s, 0 ≤ w j) (hs : ∑ j ∈ s, w j = 1)
    (hz : ∀ j ∈ s, ‖z j‖ = 1) : ‖localPhaseMean s w z‖ ≤ 1 := by
  unfold localPhaseMean
  calc
    _ ≤ ∑ j ∈ s, ‖(w j : ℂ) * z j‖ := norm_sum_le _ _
    _ = 1 := by
      rw [← hs]
      apply Finset.sum_congr rfl
      intro j hj
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw j hj),
        hz j hj, mul_one]

/-- The full product's squared support mass above a degree threshold is at most the
weighted phase energy times (2π)² divided by the threshold. -/
theorem tensorCirclePhase_degree_tail {I S : Type*} [Fintype I] [DecidableEq I]
    (s : Finset S) (w : I → S → ℝ) (a : I → S → AddCircle (1 : ℝ))
    (hw : ∀ i j, j ∈ s → 0 ≤ w i j) (hs : ∀ i, ∑ j ∈ s, w i j = 1)
    (D : ℕ) (hD : 0 < D) :
    ∑ u : I → Bool, (if D ≤ activeDegree u then
      (∑ x ∈ Fintype.piFinset (fun _ : I => s), (∏ i, w i (x i)) *
        ‖tensorPhaseMode s w (fun i j => (AddCircle.toCircle (a i j) : ℂ)) u x‖ ^ 2)
      else 0) ≤
    ((2 * Real.pi) ^ 2 * ∑ i, ∑ j ∈ s, w i j * ‖a i j‖ ^ 2) / (D : ℝ) := by
  let z : I → S → ℂ := fun i j => (AddCircle.toCircle (a i j) : ℂ)
  let p : I → ℝ := fun i => 1 - ‖localPhaseMean s (w i) (z i)‖ ^ 2
  have hu : ∀ i j, j ∈ s → ‖z i j‖ = 1 := fun _ _ _ => Circle.norm_coe _
  have hp0 (i : I) : 0 ≤ p i := by
    unfold p
    have h := norm_localPhaseMean_le_one s (w i) (z i) (hw i) (hs i) (hu i)
    have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
    linarith
  have hp1 (i : I) : p i ≤ 1 := by dsimp [p]; linarith [sq_nonneg ‖localPhaseMean s (w i) (z i)‖]
  have hm (u : I → Bool) :
      ∑ x ∈ Fintype.piFinset (fun _ : I => s),
        (∏ i, w i (x i)) * ‖tensorPhaseMode s w z u x‖ ^ 2 = bernoulliWeight p u :=
    tensorPhaseMode_sqMass s w z hs hu u
  change (∑ u : I → Bool, (if D ≤ activeDegree u then
      (∑ x ∈ Fintype.piFinset (fun _ : I => s), (∏ i, w i (x i)) *
        ‖tensorPhaseMode s w z u x‖ ^ 2) else 0)) ≤ _
  simp only [hm]
  refine (bernoulli_degree_tail p hp0 hp1 D hD).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => local_phase_active_mass_le_energy s (w i) (a i) (hw i) (hs i)

end Green17
