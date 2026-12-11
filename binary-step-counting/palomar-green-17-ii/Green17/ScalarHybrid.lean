module
public import Green17.GaussianFrequency
public import Mathlib.Tactic.Positivity

/-! Scalar characteristic-function Lindeberg replacement and finite telescoping. -/
public section
open MeasureTheory
open scoped BigOperators
namespace Green17

@[expose] noncomputable def phaseTaylor2 (x : ℝ) : ℂ :=
  1 + Complex.I * (x : ℂ) - (x : ℂ)^2 / 2

theorem phaseTaylor2_remainder (x : ℝ) :
    ‖smoothPhase 1 x - phaseTaylor2 x‖ ≤ 4 * |x|^3 := by
  by_cases hs : |x| ≤ 1
  · let z : ℂ := (x : ℂ) * Complex.I
    have hn : ‖z‖ = |x| := by simp [z, Complex.norm_real]
    have ht := Complex.exp_bound (x := z) (hn := (by decide : 0 < (3 : Nat))) (by rwa [hn])
    have hpoly : (∑ m ∈ Finset.range 3, z^m / m.factorial) = phaseTaylor2 x := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
        Nat.cast_one, pow_zero, div_one, zero_add, pow_one]
      unfold phaseTaylor2 z
      rw [mul_pow, Complex.I_sq]
      ring
    rw [hpoly, hn] at ht
    change ‖Complex.exp ((1 : ℝ) * (x : ℂ) * Complex.I) - phaseTaylor2 x‖ ≤ _
    simp only [Complex.ofReal_one, one_mul]
    apply ht.trans
    rw [mul_comm 4]
    gcongr
    norm_num [Nat.factorial]
  · have h1 : 1 ≤ |x| := le_of_lt (lt_of_not_ge hs)
    have h0 : 0 ≤ |x| := abs_nonneg x
    have he : ‖smoothPhase 1 x‖ = 1 := smoothPhase_norm _ _
    have hI : ‖Complex.I * (x : ℂ)‖ = |x| := by simp [Complex.norm_real]
    have hx : ‖(x : ℂ)^2 / 2‖ = |x|^2 / 2 := by
      simp [norm_pow, Complex.norm_real]
    have hp : ‖phaseTaylor2 x‖ ≤ (1 + |x|) + |x|^2 / 2 := by
      unfold phaseTaylor2
      refine (norm_sub_le _ _).trans ?_
      rw [hx]
      gcongr
      simpa only [norm_one, hI] using norm_add_le (1 : ℂ) (Complex.I * (x : ℂ))
    calc
      _ ≤ ‖smoothPhase 1 x‖ + ‖phaseTaylor2 x‖ := norm_sub_le _ _
      _ ≤ 1 + ((1 + |x|) + |x|^2 / 2) := by rw [he]; gcongr
      _ ≤ _ := by
        have hm := mul_le_mul_of_nonneg_right h1 h0
        have hn := mul_le_mul_of_nonneg_right h1 (sq_nonneg |x|)
        nlinarith only [h1, hm, hn]

#print axioms phaseTaylor2_remainder

theorem smoothPhase_comp_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (V : X → ℝ) (hV : AEStronglyMeasurable V μ) (t : ℝ) :
    Integrable (fun z => smoothPhase t (V z)) μ := by
  refine (integrable_const (1 : ℝ)).mono ?_ ?_
  · have h : Continuous (smoothPhase t) := by unfold smoothPhase; fun_prop
    exact h.comp_aestronglyMeasurable hV
  · exact Filter.Eventually.of_forall fun z => by simp [smoothPhase_norm]

theorem phaseTaylor2_comp_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (V : X → ℝ) (hV : Integrable V μ)
    (hV2 : Integrable (fun z => (V z)^2) μ) :
    Integrable (fun z => phaseTaylor2 (V z)) μ := by
  have h0 : Integrable (fun _ : X => (1 : ℂ)) μ := integrable_const _
  have h1 : Integrable (fun z => Complex.I * (V z : ℂ)) μ := hV.ofReal.const_mul _
  have h2 : Integrable (fun z => ((V z)^2 : ℝ) |> Complex.ofReal) μ := hV2.ofReal
  have ht := (h0.add h1).sub (h2.mul_const ((2 : ℂ)⁻¹))
  apply ht.congr
  exact Filter.Eventually.of_forall fun z => by
    simp only [phaseTaylor2, Complex.ofReal_pow, div_eq_mul_inv, Pi.add_apply, Pi.sub_apply]

theorem integral_phaseTaylor2 {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (V : X → ℝ) (hV : Integrable V μ)
    (hV2 : Integrable (fun z => (V z)^2) μ) :
    (∫ z, phaseTaylor2 (V z) ∂μ) =
      1 + Complex.I * (∫ z, V z ∂μ : ℝ) - (∫ z, (V z)^2 ∂μ : ℝ) / 2 := by
  have h0 : Integrable (fun _ : X => (1 : ℂ)) μ := integrable_const _
  have h1 : Integrable (fun z => Complex.I * (V z : ℂ)) μ := hV.ofReal.const_mul _
  have h2 : Integrable (fun z => ((V z)^2 : ℝ) |> Complex.ofReal) μ := hV2.ofReal
  simp only [phaseTaylor2, ← Complex.ofReal_pow, div_eq_mul_inv]
  have e := integral_sub (h0.add h1) (h2.mul_const ((2 : ℂ)⁻¹))
  have a := integral_add h0 h1
  simp only [Pi.add_apply] at e a
  rw [e, a, integral_const_mul, integral_mul_const, integral_complex_ofReal,
    integral_complex_ofReal, integral_const]
  simp

theorem integrated_phaseTaylor2_remainder {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (V : X → ℝ) (hV : Integrable V μ)
    (hV2 : Integrable (fun z => (V z)^2) μ)
    (hV3 : Integrable (fun z => |V z|^3) μ) :
    ‖(∫ z, smoothPhase 1 (V z) ∂μ) - ∫ z, phaseTaylor2 (V z) ∂μ‖ ≤
      4 * ∫ z, |V z|^3 ∂μ := by
  have a := smoothPhase_comp_integrable V hV.aestronglyMeasurable 1
  have b := phaseTaylor2_comp_integrable V hV hV2
  rw [← integral_sub a b]
  apply (norm_integral_le_integral_norm _).trans
  rw [← integral_const_mul]
  exact integral_mono (a.sub b).norm (hV3.const_mul 4) (fun z => phaseTaylor2_remainder (V z))

/-- Scalar one-block replacement, allowing distinct sample spaces and laws.
The offset is arbitrary, since its phase has unit norm. -/
theorem scalar_hybrid_replacement {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A : ℝ) (V : X → ℝ) (W : Y → ℝ)
    (hv : Integrable V μ) (hw : Integrable W ν)
    (hv2 : Integrable (fun x => (V x)^2) μ) (hw2 : Integrable (fun x => (W x)^2) ν)
    (hv3 : Integrable (fun x => |V x|^3) μ) (hw3 : Integrable (fun x => |W x|^3) ν)
    (mom1 : (∫ x, V x ∂μ) = ∫ x, W x ∂ν)
    (mom2 : (∫ x, (V x)^2 ∂μ) = ∫ x, (W x)^2 ∂ν) :
    ‖(∫ x, smoothPhase 1 (A + V x) ∂μ) - ∫ x, smoothPhase 1 (A + W x) ∂ν‖ ≤
      4 * ((∫ x, |V x|^3 ∂μ) + ∫ x, |W x|^3 ∂ν) := by
  have shift (b : ℝ) : smoothPhase 1 (A+b) = smoothPhase 1 A * smoothPhase 1 b := by
    unfold smoothPhase
    rw [Complex.ofReal_add, mul_add, add_mul, Complex.exp_add]
  simp only [shift, integral_const_mul, ← mul_sub, norm_mul, smoothPhase_norm, one_mul]
  have p : (∫ x, phaseTaylor2 (V x) ∂μ) = ∫ x, phaseTaylor2 (W x) ∂ν := by
    rw [integral_phaseTaylor2 V hv hv2, integral_phaseTaylor2 W hw hw2, mom1, mom2]
  have l := integrated_phaseTaylor2_remainder V hv hv2 hv3
  have r := integrated_phaseTaylor2_remainder W hw hw2 hw3
  let m := ∫ x, phaseTaylor2 (V x) ∂μ
  let v := ∫ x, smoothPhase 1 (V x) ∂μ
  let w := ∫ x, smoothPhase 1 (W x) ∂ν
  change ‖v - w‖ ≤ _
  have er : ‖m - w‖ ≤ 4 * ∫ x, |W x|^3 ∂ν := by
    change ‖(∫ x, phaseTaylor2 (V x) ∂μ) - w‖ ≤ _
    rw [p, norm_sub_rev]
    exact r
  calc
    _ = ‖(v - m) + (m - w)‖ := by congr 1; ring
    _ ≤ ‖v - m‖ + ‖m - w‖ := norm_add_le _ _
    _ ≤ _ := by linarith

theorem finite_hybrid_telescope (F : ℕ → ℂ) (Err : ℕ → ℝ) (n : ℕ)
    (h : ∀ j < n, ‖F (j+1) - F j‖ ≤ Err j) :
    ‖F n - F 0‖ ≤ ∑ j ∈ Finset.range n, Err j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    rw [Finset.sum_range_succ]
    calc
      _ = ‖(F (n+1) - F n) + (F n - F 0)‖ := by congr 1; ring
      _ ≤ ‖F (n+1) - F n‖ + ‖F n - F 0‖ := norm_add_le _ _
      _ ≤ _ := by linarith [h n (Nat.lt_succ_self n)]

#print axioms scalar_hybrid_replacement
#print axioms finite_hybrid_telescope
end Green17
