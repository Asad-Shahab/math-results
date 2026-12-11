module
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod

public section
open MeasureTheory
open scoped BigOperators
namespace Green17.PhaseHaar

variable {I H T : Type*} [Fintype I] [DecidableEq I]
  [MeasurableSpace H] [MeasurableSpace T]
variable (μ : Measure H) [SFinite μ] (ν : Measure T) [SFinite ν]

/-- Multiplication by an independent finite orthonormal score list preserves
the squared L² size of the vector of arbitrary L² coefficients. -/
theorem finiteHead_integral_sq (e : I → H → ℝ) (b : I → T → ℝ)
    (he : ∀ i, MemLp (e i) 2 μ) (hb : ∀ i, MemLp (b i) 2 ν)
    (hG : ∀ i j, (∫ x, e i x * e j x ∂μ) = if i=j then 1 else 0) :
    (∫ q, (∑ i, e i q.1 * b i q.2)^2 ∂(μ.prod ν)) =
      ∑ i, ∫ z, (b i z)^2 ∂ν := by
  have hh (i j : I) : Integrable (fun q : H × T => (e i q.1 * e j q.1) * (b i q.2 * b j q.2))
      (μ.prod ν) := (he i |>.integrable_mul (he j)).mul_prod (hb i |>.integrable_mul (hb j))
  have heq (q : H × T) : (∑ i, e i q.1 * b i q.2)^2 =
      ∑ i, ∑ j, (e i q.1 * e j q.1) * (b i q.2 * b j q.2) := by
    rw [pow_two,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [heq]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hh i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hh i j)]
  have hprod (j : I) :
      (∫ q : H × T, (e i q.1 * e j q.1) * (b i q.2 * b j q.2) ∂(μ.prod ν)) =
        (if i=j then 1 else 0) * ∫ z, b i z * b j z ∂ν := by
    rw [integral_prod_mul (fun x => e i x * e j x) (fun z => b i z * b j z),hG]
  simp_rw [hprod]
  rw [Finset.sum_eq_single i]
  · simp only [ite_true, one_mul, pow_two]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

/-- Two finite raw-head laws with equal score Gram matrices agree on the
squared L² norm, with the coefficient space left unchanged. -/
theorem finiteHead_integral_sq_replace {H' : Type*} [MeasurableSpace H']
    (μ' : Measure H') [SFinite μ'] (e : I → H → ℝ) (e' : I → H' → ℝ) (b : I → T → ℝ)
    (he : ∀ i, MemLp (e i) 2 μ) (he' : ∀ i, MemLp (e' i) 2 μ') (hb : ∀ i, MemLp (b i) 2 ν)
    (hG : ∀ i j, (∫ x, e i x * e j x ∂μ) = if i=j then 1 else 0)
    (hG' : ∀ i j, (∫ x, e' i x * e' j x ∂μ') = if i=j then 1 else 0) :
    (∫ q, (∑ i, e i q.1 * b i q.2)^2 ∂(μ.prod ν)) =
      ∫ q, (∑ i, e' i q.1 * b i q.2)^2 ∂(μ'.prod ν) := by
  rw [finiteHead_integral_sq μ ν e b he hb hG,finiteHead_integral_sq μ' ν e' b he' hb hG']

#print axioms finiteHead_integral_sq_replace
end Green17.PhaseHaar
