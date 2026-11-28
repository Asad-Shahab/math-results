module
public import Green17.BoxAverage
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! Quantitative finite truncation for the logarithmic Gaussian smoothing argument. -/
public section
open scoped BigOperators
namespace Green17
open Classical

private theorem weightedCS {Z : Type*} [Fintype Z] (p x y : Z → ℝ)
    (hp : ∀ z, 0 ≤ p z) (hx : ∀ z, 0 ≤ x z) (hy : ∀ z, 0 ≤ y z) :
    (∑ z, p z * (x z*y z))^2 ≤ (∑ z, p z * (x z)^2) * ∑ z, p z * (y z)^2 :=
  sum_sq_le_sum_mul_sum_of_pointwise Finset.univ p _ _ _
    (fun z _ => hp z) (fun z _ => mul_nonneg (hx z) (hy z))
    (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _) (fun _ _ => by rw [mul_pow])

private theorem weightedCS_le_units {Z : Type*} [Fintype Z] (p x y : Z → ℝ)
    (hp : ∀ z, 0 ≤ p z) (hx : ∀ z, 0 ≤ x z) (hy : ∀ z, 0 ≤ y z)
    (hxx : ∑ z, p z * (x z)^2 ≤ 1) (hyy : ∑ z, p z * (y z)^2 ≤ 1) :
    ∑ z, p z * (x z*y z) ≤ 1 := by
  have h := (weightedCS p x y hp hx hy).trans (mul_le_mul hxx hyy
    (Finset.sum_nonneg fun z _ => mul_nonneg (hp z) (sq_nonneg _)) (by norm_num))
  exact le_of_pow_le_pow_left₀ two_ne_zero zero_le_one (by simpa using h)

/-- A finite high-amplitude tail estimate: two applications of Cauchy–Schwarz
and the elementary Markov bound combine to give error at most a. -/
theorem finite_highAmplitude_tail {Z : Type*} [Fintype Z] (p R V : Z → ℝ)
    (hp : ∀ z, 0 ≤ p z) (hR : ∀ z, 0 ≤ R z) (hV : ∀ z, 0 ≤ V z)
    (hRR : ∑ z, p z * (R z)^2 ≤ 1) (hVV : ∑ z, p z * (V z)^4 ≤ 1)
    (a : ℝ) (ha : 0 < a) :
    (∑ z, if 1/a^2 < R z then p z * (V z * R z) else 0) ≤ a := by
  let q (z : Z) := if 1/a^2 < R z then p z else 0
  have hq (z : Z) : 0 ≤ q z := by dsimp [q]; split <;> first | exact hp z | exact le_rfl
  have hql (z : Z) : q z ≤ p z := by dsimp [q]; split <;> first | exact le_rfl | exact hp z
  have hqR : ∑ z, q z * (R z)^2 ≤ 1 :=
    (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hql z) (sq_nonneg _)).trans hRR
  have hqV : ∑ z, q z * (V z)^4 ≤ 1 :=
    (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hql z) (by positivity)).trans hVV
  have hmark (z : Z) : q z ≤ a^4 * (q z * (R z)^2) := by
    by_cases hz : 1/a^2 < R z
    · have hh : 1 ≤ a^2 * R z := by
        have h := (div_lt_iff₀ (sq_pos_of_pos ha)).mp hz
        linarith
      have hs := pow_le_pow_left₀ zero_le_one hh 2
      have ht : 1 ≤ a^4 * (R z)^2 := by nlinarith only [hs]
      nlinarith only [mul_le_mul_of_nonneg_left ht (hq z)]
    · dsimp [q]; rw [ite_eq_right hz, zero_mul, mul_zero]
  have hmass : ∑ z, q z ≤ a^4 := by
    calc
      _ ≤ ∑ z, a^4 * (q z * (R z)^2) := Finset.sum_le_sum fun z _ => hmark z
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_of_le_one_right (by positivity) hqR
  have hqV2 : ∑ z, q z * (V z)^2 ≤ a^2 := by
    apply le_of_pow_le_pow_left₀ two_ne_zero (sq_nonneg a)
    calc
      _ ≤ (∑ z, q z * ((V z)^2)^2) * ∑ z, q z * (1:ℝ)^2 := by
        simpa using weightedCS q (fun z => (V z)^2) (fun _ => 1) hq (fun _ => sq_nonneg _)
          (fun _ => zero_le_one)
      _ ≤ _ := by
        simp only [← pow_mul, one_pow, mul_one]
        exact (mul_le_mul hqV hmass (Finset.sum_nonneg fun z _ => hq z) zero_le_one).trans_eq
          (by ring)
  have hf : (∑ z, q z * (V z * R z)) ≤ a := by
    apply le_of_pow_le_pow_left₀ two_ne_zero ha.le
    exact (weightedCS q V R hq hV hR).trans
      ((mul_le_mul hqV2 hqR
        (Finset.sum_nonneg fun z _ => mul_nonneg (hq z) (sq_nonneg _)) (sq_nonneg _)).trans_eq
          (by ring))
  convert hf using 1
  apply Finset.sum_congr rfl
  intro z _
  simp [q, ite_mul]

/-- Gaussian smoothing loses at most half the input amplitude threshold
under second- and fourth-moment hypotheses. -/
theorem finite_logGaussian_smoothing_error {Z : Type*} [Fintype Z]
    (p R : Z → ℝ) (F : Z → ℂ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hp : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1) (hr : ∀ z, 0 ≤ R z)
    (hR2 : ∑ z, p z * (R z)^2 ≤ 1) (hF4 : ∑ z, p z * ‖F z‖^4 ≤ 1) :
    let D := 2 * Real.log (8/δ)
    let η := δ / (4 * D^2)
    ‖(∑ z, (p z : ℂ) * F z * (R z : ℂ)) -
      ∑ z, (p z : ℂ) * F z * (R z : ℂ) *
        (Real.exp (-η * (Real.log (R z))^2) : ℂ)‖ ≤ δ/2 := by
  classical
  dsimp only
  let a := δ/8
  let D := 2 * Real.log (8/δ)
  let η := δ / (4 * D^2)
  let Δ (z : Z) := 1 - Real.exp (-η * (Real.log (R z))^2)
  have ha : 0 < a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := by dsimp [a]; linarith
  have ha2 : a^2 ≤ a := by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ha1)]
  have hD : 0 < D := by
    have hlog : 0 < Real.log (8/δ) := Real.log_pos ((lt_div_iff₀ hδ).2 (by linarith))
    dsimp [D]
    linarith
  have hη : 0 < η := by dsimp [η]; positivity
  have hηD : η * D^2 = δ/4 := by
    dsimp [η]
    field_simp
  have hDhi : Real.exp D = 1/a^2 := by
    dsimp [D,a]
    rw [two_mul, Real.exp_add, Real.exp_log (by positivity : 0 < 8/δ)]
    field_simp
  have hDlo : Real.exp (-D) = a^2 := by
    rw [Real.exp_neg, hDhi]
    simp
  have hlow (z : Z) : 0 ≤ Δ z := by
    have hh : Real.exp (-η * (Real.log (R z))^2) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη.le) (sq_nonneg _))
    dsimp [Δ]
    linarith
  have hu (z : Z) : Δ z ≤ 1 := by
    dsimp [Δ]
    linarith [Real.exp_pos (-η * (Real.log (R z))^2)]
  have hpoint (z : Z) : R z * Δ z ≤ a^2 + (δ/4) * R z +
      (if 1/a^2 < R z then R z else 0) := by
    by_cases hhigh : 1/a^2 < R z
    · rw [ite_eq_left hhigh]
      have h := mul_le_mul_of_nonneg_left (hu z) (hr z)
      linarith [sq_nonneg a, mul_nonneg (show 0 ≤ δ/4 by positivity) (hr z)]
    rw [ite_eq_right hhigh, add_zero]
    by_cases hsmall : R z < a^2
    · have h := mul_le_mul_of_nonneg_left (hu z) (hr z)
      linarith [mul_nonneg (show 0 ≤ δ/4 by positivity) (hr z)]
    have hrpos : 0 < R z := (sq_pos_of_pos ha).trans_le (le_of_not_gt hsmall)
    have hl : -D ≤ Real.log (R z) := by
      apply (Real.le_log_iff_exp_le hrpos).2
      rw [hDlo]; exact le_of_not_gt hsmall
    have hh : Real.log (R z) ≤ D := by
      apply (Real.log_le_iff_le_exp hrpos).2
      rw [hDhi]; exact le_of_not_gt hhigh
    have hs : (Real.log (R z))^2 ≤ D^2 :=
      by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hD.le).2 (abs_le.mpr ⟨hl,hh⟩)
    have hΔ : Δ z ≤ δ/4 := by
      have hlin := Real.add_one_le_exp (-η*(Real.log (R z))^2)
      have hmul := mul_le_mul_of_nonneg_left hs hη.le
      rw [hηD] at hmul
      dsimp [Δ]
      linarith
    have h := mul_le_mul_of_nonneg_left hΔ (hr z)
    linarith [sq_nonneg a]
  have hV2 : ∑ z, p z * ‖F z‖^2 ≤ 1 := by
    apply le_of_pow_le_pow_left₀ two_ne_zero zero_le_one
    have h := weightedCS p (fun z => ‖F z‖^2) (fun _ => 1) hp (fun _ => sq_nonneg _)
      (fun _ => zero_le_one)
    simp only [mul_one, one_pow, ← pow_mul, hp1] at h
    exact h.trans (by simpa only [one_pow] using hF4)
  have hV : ∑ z, p z * ‖F z‖ ≤ 1 := by
    simpa using weightedCS_le_units p (fun z => ‖F z‖) (fun _ => 1) hp (fun _ => norm_nonneg _)
      (fun _ => zero_le_one) hV2 (by simpa using hp1.le)
  have hVR : ∑ z, p z * (‖F z‖ * R z) ≤ 1 :=
    weightedCS_le_units p _ R hp (fun _ => norm_nonneg _) hr hV2 hR2
  have hhigh := finite_highAmplitude_tail p R (fun z => ‖F z‖) hp hr (fun _ => norm_nonneg _)
    hR2 hF4 a ha
  have hsum : (∑ z, p z * (‖F z‖ * (R z * Δ z))) ≤
      a^2 * (∑ z, p z * ‖F z‖) + (δ/4) * (∑ z, p z * (‖F z‖ * R z)) +
        ∑ z, if 1/a^2 < R z then p z * (‖F z‖ * R z) else 0 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro z _
    have h := mul_le_mul_of_nonneg_left (hpoint z) (mul_nonneg (hp z) (norm_nonneg (F z)))
    by_cases hh : 1/a^2 < R z
    · rw [ite_eq_left hh] at h ⊢
      nlinarith only [h]
    · rw [ite_eq_right hh] at h ⊢
      nlinarith only [h]
  calc
    _ = ‖∑ z, (p z : ℂ) * F z * (((R z * Δ z) : ℝ) : ℂ)‖ := by
      congr 1
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro z _
      dsimp [Δ]
      simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    _ ≤ ∑ z, p z * (‖F z‖ * (R z * Δ z)) := by
      refine (norm_sum_le _ _).trans_eq ?_
      apply Finset.sum_congr rfl
      intro z _
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp z),
        abs_of_nonneg (hr z), abs_of_nonneg (hlow z)]
      ring
    _ ≤ a^2 + δ/4 + a := by
      have h₁ := mul_le_of_le_one_right (sq_nonneg a) hV
      have h₂ := mul_le_of_le_one_right (show 0 ≤ δ/4 by positivity) hVR
      linarith
    _ ≤ δ/2 := by dsimp [a] at *; linarith

end Green17

#print axioms Green17.finite_highAmplitude_tail
#print axioms Green17.finite_logGaussian_smoothing_error
