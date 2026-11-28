module

public import Green17.PhaseDecay
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Quantitative rigidity of a weighted finite phase mean, with one anchored phase. -/

public section

open Filter
open scoped BigOperators Topology

namespace Green17

/-- The squared norm of a weighted pair of unit phases, one anchored at one. -/
theorem weighted_anchored_pair_sq (a b : ℝ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(a : ℂ) + (b : ℂ) * z‖ ^ 2 =
      (a + b) ^ 2 - a * b * ‖z - 1‖ ^ 2 := by
  have hx : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := Complex.sq_norm z
    rw [hz] at h
    simp [Complex.normSq_apply, pow_two] at h ⊢
    exact h.symm
  rw [Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re, Complex.one_im, zero_mul, sub_zero, add_zero, zero_add]
  linear_combination (b ^ 2 + a * b) * hx

/-- One anchored atom bounds the displacement of a second atom by the deficit of the mean.
This form applies to all nonnegative finite probability weights, including zero weights. -/
theorem anchored_phase_deficit {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (w : ι → ℝ) (z : ι → ℂ) (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1)
    (hz : ∀ i ∈ s, ‖z i‖ = 1) {o j : ι} (ho : o ∈ s) (hj : j ∈ s)
    (hanchor : z o = 1) :
    w o * w j * ‖z j - 1‖ ^ 2 ≤
      2 * (1 - ‖∑ i ∈ s, (w i : ℂ) * z i‖) := by
  let m := ∑ i ∈ s, (w i : ℂ) * z i
  have hnorm (t : Finset ι) (ht : t ⊆ s) :
      ‖∑ i ∈ t, (w i : ℂ) * z i‖ ≤ ∑ i ∈ t, w i := by
    calc
      _ ≤ ∑ i ∈ t, ‖(w i : ℂ) * z i‖ := norm_sum_le _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i (ht hi)),
          hz i (ht hi), mul_one]
  have hm : ‖m‖ ≤ 1 := (hnorm s (fun _ h => h)).trans (le_of_eq hs)
  by_cases he : j = o
  · subst j
    rw [hanchor, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
    linarith
  let t := (s.erase o).erase j
  have ht : t ⊆ s := fun _ hi => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)
  have hjo : j ∈ s.erase o := Finset.mem_erase.mpr ⟨he, hj⟩
  have hsumw : (∑ i ∈ t, w i) + (w o + w j) = 1 := by
    have h1 := Finset.sum_erase_add (s := s) w ho
    have h2 := Finset.sum_erase_add (s := s.erase o) w hjo
    change (∑ i ∈ t, w i) + w j = _ at h2
    linarith
  let p : ℂ := (w o : ℂ) + (w j : ℂ) * z j
  have hsumm : m = (∑ i ∈ t, (w i : ℂ) * z i) + p := by
    have h1 := Finset.sum_erase_add (s := s) (fun i => (w i : ℂ) * z i) ho
    have h2 := Finset.sum_erase_add (s := s.erase o) (fun i => (w i : ℂ) * z i) hjo
    change (∑ i ∈ t, (w i : ℂ) * z i) + (w j : ℂ) * z j = _ at h2
    dsimp [m, p]
    rw [← h1, ← h2, hanchor, mul_one, add_assoc, add_comm ((w j : ℂ) * z j)]
  have hp : ‖p‖ ≤ w o + w j := by
    calc
      _ ≤ ‖(w o : ℂ)‖ + ‖(w j : ℂ) * z j‖ := norm_add_le _ _
      _ = _ := by
        rw [norm_mul, hz j hj, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hw o ho), abs_of_nonneg (hw j hj)]
  have hwle : w o + w j ≤ 1 := by
    have hnon : 0 ≤ ∑ i ∈ t, w i := Finset.sum_nonneg fun i hi => hw i (ht hi)
    linarith
  have hcomp : w o + w j - ‖p‖ ≤ 1 - ‖m‖ := by
    have hM : ‖m‖ ≤ (∑ i ∈ t, w i) + ‖p‖ := by
      rw [hsumm]
      exact (norm_add_le _ _).trans (add_le_add (hnorm t ht) (le_refl _))
    linarith
  have hpair := weighted_anchored_pair_sq (w o) (w j) (z j) (hz j hj)
  change ‖p‖ ^ 2 = _ at hpair
  have hprod : (w o + w j - ‖p‖) * (w o + w j + ‖p‖) ≤ (1 - ‖m‖) * 2 := by
    apply mul_le_mul hcomp (by linarith) (add_nonneg (add_nonneg (hw o ho) (hw j hj)) (norm_nonneg _)) (sub_nonneg.mpr hm)
  change _ ≤ 2 * (1 - ‖m‖)
  nlinarith only [hpair, hprod]

/-- Jordan's inequality bounds geodesic distance by the complex chord. -/
theorem four_norm_le_unit_circle_chord (x : AddCircle (1 : ℝ)) :
    4 * ‖x‖ ≤ ‖(AddCircle.toCircle x : ℂ) - 1‖ := by
  obtain ⟨a⟩ := x
  change 4 * ‖(a : AddCircle (1 : ℝ))‖ ≤ ‖(AddCircle.toCircle (a : AddCircle (1 : ℝ)) : ℂ) - 1‖
  let b : ℝ := a - (round a : ℝ)
  have hb : (b : AddCircle (1 : ℝ)) = a := by simp [b]
  have hnorm : ‖(a : AddCircle (1 : ℝ))‖ = |b| := by
    simp only [b, AddCircle.norm_eq, inv_one, one_mul, mul_one]
  have hbsmall : |b| ≤ 1 / 2 := by
    rw [← hnorm]
    simpa using (AddCircle.norm_le_half_period (1 : ℝ) (x := (a : AddCircle (1 : ℝ)))
      (by norm_num : (1 : ℝ) ≠ 0))
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpib : |Real.pi * b| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos hpi]
    nlinarith [mul_le_mul_of_nonneg_left hbsmall hpi.le]
  have hsin := Real.mul_abs_le_abs_sin hpib
  rw [abs_mul, abs_of_pos hpi, ← mul_assoc, div_mul_cancel₀ _ hpi.ne'] at hsin
  rw [hnorm, ← hb, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  have hex : Complex.exp (↑(2 * Real.pi / 1 * b) * Complex.I) =
      Complex.exp (Complex.I * (↑(2 * Real.pi * b) : ℂ)) := by
    simp [div_one, mul_comm]
  rw [hex, Complex.norm_exp_I_mul_ofReal_sub_one]
  have hs : (2 * Real.pi * b) / 2 = Real.pi * b := by ring
  rw [hs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

/-- A quantitative bound for each weighted local circle energy in terms of the
norm deficit of its phase expectation, assuming one supported anchor is zero. -/
theorem anchored_circle_energy_le_deficit {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (w : ι → ℝ) (a : ι → AddCircle (1 : ℝ))
    (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1)
    {o j : ι} (ho : o ∈ s) (hj : j ∈ s) (hanchor : a o = 0) :
    16 * w o * w j * ‖a j‖ ^ 2 ≤
      2 * (1 - ‖∑ i ∈ s, (w i : ℂ) * (AddCircle.toCircle (a i) : ℂ)‖) := by
  have h := anchored_phase_deficit s w
    (fun i => (AddCircle.toCircle (a i) : ℂ)) hw hs
    (fun i _ => Circle.norm_coe _) ho hj (by simp [hanchor])
  have hc := pow_le_pow_left₀ (by positivity : 0 ≤ 4 * ‖a j‖)
    (four_norm_le_unit_circle_chord (a j)) 2
  have hmul := mul_le_mul_of_nonneg_left hc (mul_nonneg (hw o ho) (hw j hj))
  calc
    _ = w o * w j * (4 * ‖a j‖) ^ 2 := by ring
    _ ≤ _ := hmul.trans h

/-- As soon as one positive-weight atom escapes the scalar bounded-energy subgroup,
the independent-coordinate phase product tends to zero. The anchor atom is zero in
every coordinate. -/
theorem anchored_phase_product_vanishes {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hs : ∑ i ∈ s, w i = 1)
    {N : ℕ → ℕ} (U : Ultrafilter ℕ) (a : ι → ScalarPhaseArray N)
    {o j : ι} (ho : o ∈ s) (hj : j ∈ s) (hwo : 0 < w o) (hwj : 0 < w j)
    (hanchor : a o = 0) (hescape : a j ∉ boundedPhaseSubgroup N U) :
    Tendsto (fun n => ∏ i : Fin (N n),
      ∑ x ∈ s, (w x : ℂ) * (AddCircle.toCircle (a x n i) : ℂ)) (U : Filter ℕ) (𝓝 0) := by
  let z : (n : ℕ) → Fin (N n) → ℂ := fun n i =>
    ∑ x ∈ s, (w x : ℂ) * (AddCircle.toCircle (a x n i) : ℂ)
  let c := 8 * w o * w j
  have hc : 0 < c := by dsimp [c]; positivity
  refine product_tendsto_zero_of_deficit_tendsto_atTop _ N z (tendsto_atTop.2 fun M => ?_)
  have hlim := (tendsto_atTop.1 (energy_tendsto_atTop_of_not_bounded U (a j) hescape))
    (M / c)
  filter_upwards [hlim] with n hn
  have hlocal (i : Fin (N n)) : c * ‖a j n i‖ ^ 2 ≤ 1 - ‖z n i‖ := by
    have h0 : a o n i = 0 := by rw [hanchor]; rfl
    have h := anchored_circle_energy_le_deficit s w (fun x => a x n i) hw hs ho hj h0
    dsimp [c, z]
    linarith only [h]
  calc
    M ≤ c * scalarPhaseEnergy (a j) n := by
      have hh := (div_le_iff₀ hc).mp hn
      simpa [mul_comm] using hh
    _ = ∑ i, c * ‖a j n i‖ ^ 2 := by
      unfold scalarPhaseEnergy
      exact Finset.mul_sum _ _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ => hlocal i

end Green17
