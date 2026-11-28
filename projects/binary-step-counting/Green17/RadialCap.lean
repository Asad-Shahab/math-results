module

public import Green17.Variational
public import Mathlib.Analysis.Complex.Basic

/-! Radial truncation for a complex-valued inverse witness. -/

public section

open scoped BigOperators

namespace Green17

/-- Radially cap the norm at a real radius, leaving the closed ball unchanged. -/
@[expose] noncomputable def radialCap (M : ℝ) (z : ℂ) : ℂ :=
  if ‖z‖ ≤ M then z else ((M / ‖z‖ : ℝ) : ℂ) * z

theorem norm_radialCap_eq_min {M : ℝ} (hM : 0 ≤ M) (z : ℂ) :
    ‖radialCap M z‖ = min M ‖z‖ := by
  by_cases h : ‖z‖ ≤ M
  · simp [radialCap, h]
  · have hz : 0 < ‖z‖ := lt_of_le_of_lt hM (lt_of_not_ge h)
    rw [radialCap, ite_eq_right h, min_eq_left (le_of_lt (lt_of_not_ge h)), norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hM hz.le)]
    exact div_mul_cancel₀ _ hz.ne'

theorem norm_radialCap_le {M : ℝ} (hM : 0 ≤ M) (z : ℂ) :
    ‖radialCap M z‖ ≤ ‖z‖ := by
  rw [norm_radialCap_eq_min hM]
  exact min_le_right _ _

/-- The scalar first-moment truncation error is bounded by a squared moment divided
by the positive cutoff. -/
theorem norm_sub_radialCap_le_sq_div {M : ℝ} (hM : 0 < M) (z : ℂ) :
    ‖z - radialCap M z‖ ≤ ‖z‖ ^ 2 / M := by
  by_cases h : ‖z‖ ≤ M
  · rw [radialCap, ite_eq_left h, sub_self, norm_zero]
    positivity
  · have hzM : M < ‖z‖ := lt_of_not_ge h
    have hz : 0 < ‖z‖ := hM.trans hzM
    have hd : 0 ≤ 1 - M / ‖z‖ :=
      sub_nonneg.mpr ((div_le_one₀ hz).2 hzM.le)
    have he : z - ((M / ‖z‖ : ℝ) : ℂ) * z =
        ((1 - M / ‖z‖ : ℝ) : ℂ) * z := by push_cast; ring
    rw [radialCap, ite_eq_right h, he, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hd]
    have hw : (1 - M / ‖z‖) * ‖z‖ = ‖z‖ - M := by
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hz.ne']
    rw [hw]
    apply (le_div_iff₀ hM).2
    nlinarith only [sq_nonneg M, mul_nonneg hM.le (sub_nonneg.mpr hzM.le),
      mul_nonneg (norm_nonneg z) (sub_nonneg.mpr hzM.le)]

/-- Weighted finite form of the truncation error bound. -/
theorem weighted_radialCap_error {I : Type*} (s : Finset I) (p : I → ℝ) (z : I → ℂ)
    (hp : ∀ i ∈ s, 0 ≤ p i) {M : ℝ} (hM : 0 < M) :
    ∑ i ∈ s, p i * ‖z i - radialCap M (z i)‖ ≤
      (∑ i ∈ s, p i * ‖z i‖ ^ 2) / M := by
  calc
    _ ≤ ∑ i ∈ s, p i * (‖z i‖ ^ 2 / M) :=
      Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (norm_sub_radialCap_le_sq_div hM (z i)) (hp i hi)
    _ = _ := by simp [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]


/-- Capping a complex inverse-theorem witness retains correlation up to 1/M and
does not increase the squared mass of its real phase-weighted part. -/
theorem capped_inverse_witness {I : Type*} (s : Finset I) (p r : I → ℝ)
    (z P : I → ℂ) (hp : ∀ i ∈ s, 0 ≤ p i) (hr : ∀ i ∈ s, |r i| ≤ 1)
    (hP : ∀ i ∈ s, ‖P i‖ = 1) {M : ℝ} (hM : 0 < M)
    (hz : ∑ i ∈ s, p i * ‖z i‖ ^ 2 ≤ 1) :
    (∑ i ∈ s, p i * (r i * (P i * radialCap M (z i)).re)) ≥
      (∑ i ∈ s, p i * (r i * (P i * z i).re)) - 1/M ∧
    ∑ i ∈ s, p i * ((P i * radialCap M (z i)).re) ^ 2 ≤ 1 := by
  constructor
  · have hpoint (i : I) (hi : i ∈ s) :
        p i * (r i * (P i * z i).re) -
          p i * (r i * (P i * radialCap M (z i)).re)
        ≤ p i * ‖z i - radialCap M (z i)‖ := by
      rw [← mul_sub]
      apply mul_le_mul_of_nonneg_left _ (hp i hi)
      rw [← mul_sub, ← Complex.sub_re, ← mul_sub]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      calc
        _ ≤ 1 * ‖P i * (z i - radialCap M (z i))‖ :=
          mul_le_mul (hr i hi) (Complex.abs_re_le_norm _) (abs_nonneg _) zero_le_one
        _ = _ := by rw [norm_mul, hP i hi, one_mul, one_mul]
    have hsum := Finset.sum_le_sum (fun i hi => hpoint i hi)
    rw [Finset.sum_sub_distrib] at hsum
    have hcap := weighted_radialCap_error s p z hp hM
    have hc := div_le_div_of_nonneg_right hz hM.le
    linarith only [hsum, hcap, hc]
  · refine (Finset.sum_le_sum (fun i hi => ?_)).trans hz
    apply mul_le_mul_of_nonneg_left _ (hp i hi)
    have he : |(P i * radialCap M (z i)).re| ≤ ‖z i‖ := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, hP i hi, one_mul]
      exact norm_radialCap_le hM.le _
    have hh := pow_le_pow_left₀ (abs_nonneg _) he 2
    simpa only [sq_abs] using hh


/-- The whole finite variational update: a normalized complex inverse witness of
correlation δ improves the squared loss by at least δ²/4 after radial capping
and clipping. No inverse theorem is assumed by this lemma. -/
theorem inverse_witness_improves_square_loss {I : Type*} (s : Finset I)
    (p f h : I → ℝ) (z P : I → ℂ)
    (hp : ∀ i ∈ s, 0 ≤ p i)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) (hh : ∀ i ∈ s, 0 ≤ h i ∧ h i ≤ 1)
    (hP : ∀ i ∈ s, ‖P i‖ = 1)
    {δ : ℝ} (hδ : 0 < δ)
    (hcorr : δ ≤ ∑ i ∈ s, p i * ((f i - h i) * (P i * z i).re))
    (hz : ∑ i ∈ s, p i * ‖z i‖ ^ 2 ≤ 1) :
    ∑ i ∈ s, p i *
        (f i - clamp01 (h i + (δ / 2) * (P i * radialCap (2 / δ) (z i)).re)) ^ 2 ≤
      (∑ i ∈ s, p i * (f i - h i) ^ 2) - δ ^ 2 / 4 := by
  have hr : ∀ i ∈ s, |f i - h i| ≤ 1 := by
    intro i hi
    rcases hf i hi with ⟨hf0, hf1⟩
    rcases hh i hi with ⟨hh0, hh1⟩
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hM : 0 < (2 : ℝ) / δ := div_pos (by norm_num) hδ
  obtain ⟨hc, hw⟩ := capped_inverse_witness s p (fun i => f i - h i)
    z P hp hr hP hM hz
  have hn : 1 / ((2 : ℝ) / δ) = δ / 2 := by rw [one_div_div]
  rw [hn] at hc
  apply clipped_square_loss_decrease s p f h _ hp hf δ hδ _ hw
  linarith only [hc, hcorr]

end Green17
