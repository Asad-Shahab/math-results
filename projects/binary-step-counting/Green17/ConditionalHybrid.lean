module
public import Green17.ScalarHybrid

/-! Conditional expectation, matched vector moments, and influence summation. -/
public section
open MeasureTheory
open scoped BigOperators
namespace Green17

/-- Integrating over the unchanged blocks preserves the conditional replacement bound.
The unchanged variables may affect the offset and the full coefficient vector. -/
theorem conditional_scalar_hybrid_replacement
    {Z X Y : Type*} [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y]
    {ρ : Measure Z} {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A : Z → ℝ) (V : Z → X → ℝ) (W : Z → Y → ℝ)
    (hv : ∀ z, Integrable (V z) μ) (hw : ∀ z, Integrable (W z) ν)
    (hv2 : ∀ z, Integrable (fun x => (V z x)^2) μ)
    (hw2 : ∀ z, Integrable (fun x => (W z x)^2) ν)
    (hv3 : ∀ z, Integrable (fun x => |V z x|^3) μ)
    (hw3 : ∀ z, Integrable (fun x => |W z x|^3) ν)
    (mom1 : ∀ᵐ z ∂ρ, (∫ x, V z x ∂μ) = ∫ x, W z x ∂ν)
    (mom2 : ∀ᵐ z ∂ρ, (∫ x, (V z x)^2 ∂μ) = ∫ x, (W z x)^2 ∂ν)
    (hleft : Integrable (fun z => ∫ x, smoothPhase 1 (A z + V z x) ∂μ) ρ)
    (hright : Integrable (fun z => ∫ x, smoothPhase 1 (A z + W z x) ∂ν) ρ)
    (hthirdleft : Integrable (fun z => ∫ x, |V z x|^3 ∂μ) ρ)
    (hthirdright : Integrable (fun z => ∫ x, |W z x|^3 ∂ν) ρ) :
    ‖(∫ z, ∫ x, smoothPhase 1 (A z + V z x) ∂μ ∂ρ) -
      ∫ z, ∫ x, smoothPhase 1 (A z + W z x) ∂ν ∂ρ‖ ≤
    4 * ((∫ z, ∫ x, |V z x|^3 ∂μ ∂ρ) + ∫ z, ∫ x, |W z x|^3 ∂ν ∂ρ) := by
  rw [← integral_sub hleft hright, ← integral_add hthirdleft hthirdright, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae (hleft.sub hright).norm
    ((hthirdleft.add hthirdright).const_mul 4) ?_)
  filter_upwards [mom1, mom2] with z a b
  exact scalar_hybrid_replacement (A z) (V z) (W z) (hv z) (hw z) (hv2 z) (hw2 z)
    (hv3 z) (hw3 z) a b

/-- Bounding every coordinate influence by `δ` converts a third-moment
telescoping bound into a square-root tail error. -/
theorem finite_hybrid_telescope_influence (F : ℕ → ℂ) (I : ℕ → ℝ)
    (C δ : ℝ) (n : ℕ) (hC : 0 ≤ C) (hI : ∀ j < n, 0 ≤ I j ∧ I j ≤ δ)
    (h : ∀ j < n, ‖F (j+1) - F j‖ ≤ C * (I j * Real.sqrt (I j))) :
    ‖F n - F 0‖ ≤ (C * Real.sqrt δ) * ∑ j ∈ Finset.range n, I j := by
  refine (finite_hybrid_telescope F _ n h).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  obtain ⟨ha,hb⟩ := hI j (Finset.mem_range.mp hj)
  have ht := Real.sqrt_le_sqrt hb
  calc
    _ ≤ C * (I j * Real.sqrt δ) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht ha) hC
    _ = _ := by ring

#print axioms conditional_scalar_hybrid_replacement
#print axioms finite_hybrid_telescope_influence

theorem linear_score_sq {D : Type*} [Fintype D] (a v : D → ℝ) :
    (∑ i, a i * v i)^2 = ∑ i, ∑ j, (a i * a j) * (v i * v j) := by
  rw [pow_two, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl fun i _ => ?_
  apply Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Matched one-site vector means and full second-moment matrices give
matched scalar means and second moments for each deterministic coefficient vector. -/
theorem linear_score_moments_match
    {D X Y : Type*} [Fintype D] [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y}
    (a : D → ℝ) (V : D → X → ℝ) (W : D → Y → ℝ)
    (hv : ∀ i, Integrable (V i) μ) (hw : ∀ i, Integrable (W i) ν)
    (hvv : ∀ i j, Integrable (fun x => V i x * V j x) μ)
    (hww : ∀ i j, Integrable (fun x => W i x * W j x) ν)
    (m1 : ∀ i, (∫ x, V i x ∂μ) = ∫ x, W i x ∂ν)
    (m2 : ∀ i j, (∫ x, V i x * V j x ∂μ) = ∫ x, W i x * W j x ∂ν) :
    ((∫ x, (∑ i, a i * V i x) ∂μ) = ∫ x, (∑ i, a i * W i x) ∂ν) ∧
      ((∫ x, (∑ i, a i * V i x)^2 ∂μ) = ∫ x, (∑ i, a i * W i x)^2 ∂ν) := by
  constructor
  · rw [integral_finsetSum _ (fun i _ => (hv i).const_mul (a i)),
      integral_finsetSum _ (fun i _ => (hw i).const_mul (a i))]
    simp only [integral_const_mul, m1]
  · simp only [linear_score_sq]
    have lhs (i j : D) : Integrable (fun x => (a i * a j) * (V i x * V j x)) μ :=
      (hvv i j).const_mul _
    have rhs (i j : D) : Integrable (fun x => (a i * a j) * (W i x * W j x)) ν :=
      (hww i j).const_mul _
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => lhs i j)),
      integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => rhs i j))]
    apply Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => lhs i j), integral_finsetSum _ (fun j _ => rhs i j)]
    simp only [integral_const_mul, m2]

#print axioms linear_score_moments_match
end Green17
