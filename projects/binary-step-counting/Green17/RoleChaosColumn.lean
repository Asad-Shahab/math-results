module
public import Green17.ExactLinearWickPolynomial
public import Green17.PrimitiveFiniteForm
public import Green17.WickPolynomialContinuity
public import Green17.PrimitiveGaussianReference
public import Green17.RolePrimitiveTransport
public import Mathlib.MeasureTheory.Measure.OpenPos

public section
open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped BigOperators Topology NNReal
namespace Green17.SymmetricChaos
open HermiteProduct

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem std_isOpenPosMeasure : Measure.IsOpenPosMeasure (std ι) := by
  letI : Measure.IsOpenPosMeasure (gaussianReal (0:ℝ) (1:ℝ≥0)) :=
    (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1:ℝ≥0) ≠ 0)).isOpenPosMeasure
  exact inferInstanceAs (Measure.IsOpenPosMeasure (Measure.pi fun _ : ι => gaussianReal 0 1))

/-- A product of linear slots is the Wick polynomial for their
linear covariance, evaluated pointwise after collecting symmetric words. -/
theorem chaos_slotProduct (d : ℕ) (A : Fin d → ι → ℝ) :
    chaos (fun w : Fin d → ι => ∏ i, A i (w i)) =
      fun x : ι → ℝ => covarianceWick
        (fun i j => ∑ k, A i k * A j k)
        (fun i => ∑ k, A i k * x k) (List.ofFn (fun i : Fin d => i)) := by
  let C (i : Fin d) (w : Fin 1 → ι) := A i (w 0)
  let f : List (Fin d) := List.ofFn (fun i : Fin d => i)
  let e (i : Fin d) : Fin 1 ≃ {r : Fin d // r = i} :=
    { toFun := fun _ => ⟨i,rfl⟩
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun x => Subtype.ext x.property.symm }
  have hL : chaosL2 (fun w : Fin d → ι => ∏ i, A i (w i)) =
      canonicalListWickL2 (fun _ : Fin d => 1) C f := by
    change chaosL2 (fun w : Fin d → ι => ∏ i, A i (w i)) =
      canonicalListWickL2 (fun _ : Fin d => 1) C (List.ofFn (Equiv.refl (Fin d)))
    rw [canonicalListWick_ofFn _ _ d (Equiv.refl (Fin d))]
    have he := chaosL2_literalTensor_eq_canonical (fun i : Fin d => i)
      (fun _ => 1) e C
    change chaosL2 (fun w : Fin d → ι => ∏ i, A i (w i)) = _
    rw [← he]
    rfl
  have hK (i j : Fin d) : (∑ w : Fin 1 → ι, C i w * C j w) = ∑ k, A i k * A j k := by
    exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι) _ _ (fun _ => rfl)
  have hC (x : ι → ℝ) (i : Fin d) : chaos (C i) x = ∑ k, A i k * x k :=
    chaos_linear_dot _ _
  have hc := canonicalListWickL2_linear_ae C f
  rw [← hL] at hc
  have hae := (chaosL2_coefficients_ae _).symm.trans hc
  letI : Measure.IsOpenPosMeasure (std ι) := std_isOpenPosMeasure
  apply Measure.eq_of_ae_eq (μ := std ι)
  · simpa only [hK,hC] using hae
  · exact continuous_chaos _
  · apply continuous_covarianceWick_comp
    intro j
    exact continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_apply i))

#print axioms chaos_slotProduct
end Green17.SymmetricChaos
