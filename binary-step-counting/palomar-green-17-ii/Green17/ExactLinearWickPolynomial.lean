module
public import Green17.LinearReferenceMoments

public section
open MeasureTheory Filter WithLp
open scoped Topology BigOperators
namespace Green17.SymmetricChaos
open HermiteProduct

variable {J ι : Type*} [Fintype ι] [DecidableEq ι]

theorem pure_primitive_covariance_linear (A : J → (Fin 1 → ι) → ℝ) :
    primitiveListCovariance (fun _ : Unit => ι) (pure ()) (fun _ : J => 1)
      (fun j => constantLinearPrimitive (A j)) = fun a b => ∑ w, A a w * A b w := by
  funext a b
  let U : Ultrafilter Unit := pure ()
  let B := fun j => constantLinearPrimitive (A j)
  change primitiveListCovariance (fun _ : Unit => ι) U (fun _ : J => 1) B a b = _
  unfold primitiveListCovariance
  rw [dite_eq_left rfl]
  have h := primitiveCovarianceEval_tendsto (fun _ : Unit => ι) U rfl (B a) (B b)
  change Tendsto _ ((pure () : Ultrafilter Unit) : Filter Unit) _ at h
  rw [Ultrafilter.coe_pure] at h
  have hh := tendsto_nhds_unique h (tendsto_pure_nhds (primitiveCovarianceEval
    (fun _ : Unit => ι) rfl (B a) (B b)) ())
  rw [hh]
  change (Nat.factorial 1 : ℝ) * (∑ w, A a w * A b w) = _
  norm_num

/-- The covariance-Wick identification is exact for linear Gaussian forms
in every dimension. -/
theorem canonicalListWickL2_linear_ae (A : J → (Fin 1 → ι) → ℝ) (L : List J) :
    (canonicalListWickL2 (fun _ : J => 1) A L : (ι → ℝ) → ℝ) =ᵐ[std ι] fun x =>
      covarianceWick (fun a b => ∑ w, A a w * A b w) (fun j => chaos (A j) x) L := by
  let U : Ultrafilter Unit := pure ()
  let B := fun j => constantLinearPrimitive (A j)
  obtain ⟨F,_,hF,hlim⟩ := primitiveWickPolynomial_approx (fun _ : Unit => ι) U
    (fun _ : J => 1) (fun _ => Nat.one_pos) B
    (fun j => degree_one_is_primitive _ U (B j)) L
  change Tendsto _ ((pure () : Ultrafilter Unit) : Filter Unit) _ at hlim
  rw [Ultrafilter.coe_pure] at hlim
  have hzero := tendsto_nhds_unique (tendsto_pure_nhds
    (fun i : Unit => ‖F i - canonicalListWickL2 (fun _ : J => 1) A L‖) ()) hlim
  have he : F () = canonicalListWickL2 (fun _ : J => 1) A L :=
    sub_eq_zero.mp (norm_eq_zero.mp hzero)
  have hx := hF ()
  change (F () : (ι → ℝ) → ℝ) =ᵐ[std ι] fun x =>
    covarianceWick (primitiveListCovariance (fun _ : Unit => ι) (pure ())
      (fun _ : J => 1) (fun j => constantLinearPrimitive (A j))) (fun j => chaos (A j) x) L at hx
  rw [pure_primitive_covariance_linear,he] at hx
  exact hx

#print axioms canonicalListWickL2_linear_ae
end Green17.SymmetricChaos
