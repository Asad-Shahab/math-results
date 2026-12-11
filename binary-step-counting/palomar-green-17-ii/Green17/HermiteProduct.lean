module
public import Green17.HermiteGaussian
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Analysis.InnerProductSpace.l2Space

public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace
namespace Green17.HermiteProduct
open HermiteGaussian
variable {ι : Type*} [Fintype ι]

@[expose] noncomputable def std (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι => gaussianReal 0 1)

@[expose] noncomputable def raw (a : ι → ℕ) (x : ι → ℝ) : ℝ := ∏ i, H (a i) (x i)

@[expose] noncomputable def factorialWeight (a : ι → ℕ) : ℝ :=
  ∏ i, ((a i).factorial : ℝ)

theorem factorialWeight_pos (a : ι → ℕ) : 0 < factorialWeight a :=
  Finset.prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos (a i)

theorem integrable_raw_mul (a b : ι → ℕ) :
    Integrable (fun x => raw a x * raw b x) (std ι) := by
  simpa only [raw, std, Finset.prod_mul_distrib] using
    (Integrable.fintype_prod (fun i : ι => integrable_H_mul_standard (a i) (b i)))

theorem integral_raw_mul [DecidableEq (ι → ℕ)] (a b : ι → ℕ) :
    (∫ x, raw a x * raw b x ∂std ι) = if a = b then factorialWeight a else 0 := by
  unfold raw std
  simp_rw [← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod (fun i x => H (a i) x * H (b i) x)]
  simp_rw [integral_H_mul_standard]
  by_cases h : a = b
  · subst b
    simp [factorialWeight]
  · have he : ∃ i : ι, a i ≠ b i := by
      by_contra! nh
      exact h (funext nh)
    obtain ⟨i, hi⟩ := he
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

@[expose] noncomputable def ψ (a : ι → ℕ) (x : ι → ℝ) : ℝ :=
  (Real.sqrt (factorialWeight a))⁻¹ * raw a x

theorem continuous_raw (a : ι → ℕ) : Continuous (raw a) := by
  unfold raw
  apply continuous_finsetProd
  intro i _
  simp only [H_eval_map]
  exact (Polynomial.continuous _).comp (continuous_apply i)

theorem continuous_ψ (a : ι → ℕ) : Continuous (ψ a) :=
  continuous_const.mul (continuous_raw a)

theorem integrable_ψ_mul (a b : ι → ℕ) :
    Integrable (fun x => ψ a x * ψ b x) (std ι) := by
  convert (integrable_raw_mul a b).const_mul
    ((Real.sqrt (factorialWeight a))⁻¹ * (Real.sqrt (factorialWeight b))⁻¹) using 1
  funext x
  simp only [ψ]
  ring

theorem integral_ψ_mul [DecidableEq (ι → ℕ)] (a b : ι → ℕ) :
    (∫ x, ψ a x * ψ b x ∂std ι) = if a = b then 1 else 0 := by
  have he : ∀ x, ψ a x * ψ b x =
      ((Real.sqrt (factorialWeight a))⁻¹ * (Real.sqrt (factorialWeight b))⁻¹) *
        (raw a x * raw b x) := by intro x; simp only [ψ]; ring
  simp_rw [he, integral_const_mul, integral_raw_mul]
  split_ifs with h
  · subst b
    have hp := factorialWeight_pos a
    rw [← mul_inv, ← pow_two, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  · simp

theorem memLp_ψ (a : ι → ℕ) : MemLp (ψ a) 2 (std ι) := by
  rw [memLp_two_iff_integrable_sq (continuous_ψ a).aestronglyMeasurable]
  simpa only [pow_two] using integrable_ψ_mul a a

@[expose] noncomputable def ψL2 (a : ι → ℕ) : (ι → ℝ) →₂[std ι] ℝ :=
  (memLp_ψ a).toLp (ψ a)

theorem orthonormal_ψL2 : Orthonormal ℝ (ψL2 (ι := ι)) := by
  classical
  rw [orthonormal_iff_ite]
  intro a b
  rw [MeasureTheory.L2.inner_def]
  refine Eq.trans (integral_congr_ae ?_) (integral_ψ_mul a b)
  filter_upwards [(memLp_ψ a).coeFn_toLp, (memLp_ψ b).coeFn_toLp] with x hax hbx
  rw [ψL2,ψL2,hax,hbx]
  exact mul_comm _ _

@[expose] noncomputable def synthesis :
    lp (fun _ : ι → ℕ => ℝ) 2 →ₗᵢ[ℝ] ((ι → ℝ) →₂[std ι] ℝ) :=
  (orthonormal_ψL2 (ι := ι)).orthogonalFamily.linearIsometry

theorem synthesis_apply (c : lp (fun _ : ι → ℕ => ℝ) 2) :
    synthesis c = ∑' a, c a • ψL2 a := rfl

theorem inner_synthesis (c d : lp (fun _ : ι → ℕ => ℝ) 2) :
    inner ℝ (synthesis c) (synthesis d) = ∑' a, c a * d a := by
  rw [LinearIsometry.inner_map_map, lp.inner_eq_tsum]
  congr 1
  funext a
  exact mul_comm _ _

section Independent
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ι → Ω → ℝ}

theorem joint_standard (hind : iIndepFun X μ) (hmeas : ∀ i, AEMeasurable (X i) μ)
    (hlaw : ∀ i, μ.map (X i) = gaussianReal 0 1) :
    μ.map (fun ω i => X i ω) = std ι := by
  rw [hind.map_fun_eq_pi_map hmeas]
  simp_rw [hlaw]
  rfl

theorem integrable_ψ_mul_independent (hind : iIndepFun X μ)
    (hmeas : ∀ i, AEMeasurable (X i) μ) (hlaw : ∀ i, μ.map (X i) = gaussianReal 0 1)
    (a b : ι → ℕ) : Integrable (fun ω => ψ a (fun i => X i ω) * ψ b (fun i => X i ω)) μ := by
  have h := integrable_ψ_mul a b
  rw [← joint_standard hind hmeas hlaw] at h
  exact h.comp_aemeasurable (AEMeasurable.of_eval hmeas)

theorem integral_ψ_mul_independent [DecidableEq (ι → ℕ)] (hind : iIndepFun X μ)
    (hmeas : ∀ i, AEMeasurable (X i) μ) (hlaw : ∀ i, μ.map (X i) = gaussianReal 0 1)
    (a b : ι → ℕ) :
    (∫ ω, ψ a (fun i => X i ω) * ψ b (fun i => X i ω) ∂μ) = if a = b then 1 else 0 := by
  have hc : Continuous (fun x => ψ a x * ψ b x) := (continuous_ψ a).mul (continuous_ψ b)
  rw [← integral_map (AEMeasurable.of_eval hmeas) hc.aestronglyMeasurable,
    joint_standard hind hmeas hlaw]
  exact integral_ψ_mul a b
end Independent

#print axioms orthonormal_ψL2
#print axioms inner_synthesis
#print axioms integral_ψ_mul_independent
end Green17.HermiteProduct
