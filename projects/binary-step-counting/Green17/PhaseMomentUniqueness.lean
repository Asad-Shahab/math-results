module
public import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Fourier.BoundedContinuousFunctionChar

/-! Finite measures on a Polish space are determined by the integrals of a
separating group of continuous circle-valued coordinates. -/
public section
open MeasureTheory BoundedContinuousFunction
open scoped Topology
namespace Green17.PhaseHaar

section
variable {X A : Type*} [TopologicalSpace X] [Group A]
variable (φ : A →* (X → Circle)) (hφ : ∀ a, Continuous (φ a))

/-- View the circle coordinates as bounded complex-valued continuous functions. -/
@[expose] noncomputable def circleCoordinate (a : A) : X →ᵇ ℂ where
  toFun x := φ a x
  continuous_toFun := continuous_subtype_val.comp (hφ a)
  map_bounded' := ⟨2, fun x y => (dist_le_norm_add_norm _ _).trans (by simpa only [Circle.norm_coe] using (show (1:ℝ)+1 ≤ 2 from le_of_eq (by ring)))⟩

@[simp] theorem circleCoordinate_apply (a : A) (x : X) :
    circleCoordinate φ hφ a x = (φ a x : ℂ) := rfl

private noncomputable def circleCoordinates : A →* (X →ᵇ ℂ) where
  toFun := circleCoordinate φ hφ
  map_one' := by ext x; simp
  map_mul' a b := by ext x; simp

private noncomputable def circleAlgebra : MonoidAlgebra ℂ A →ₐ[ℂ] (X →ᵇ ℂ) :=
  MonoidAlgebra.lift ℂ (X →ᵇ ℂ) A (circleCoordinates φ hφ)

private theorem circleAlgebra_apply (w : MonoidAlgebra ℂ A) (x : X) :
    circleAlgebra φ hφ w x = w.coeff.sum (fun a z => z * (φ a x : ℂ)) := by
  simp [circleAlgebra, circleCoordinates, MonoidAlgebra.lift_apply, Finsupp.sum, smul_eq_mul]

private theorem star_mem_circleAlgebra_range {f : X →ᵇ ℂ}
    (hf : f ∈ (circleAlgebra φ hφ).range) : star f ∈ (circleAlgebra φ hφ).range := by
  obtain ⟨w,rfl⟩ := hf
  let z := w.map (starRingEnd ℂ).toAddMonoidHom
  let e : A ↪ A := ⟨Inv.inv, inv_injective⟩
  refine ⟨.ofCoeff <| z.coeff.embDomain e,?_⟩
  ext x
  simp [circleAlgebra_apply,Finsupp.sum_embDomain,z,Finsupp.sum_mapRange_index,e,
    -Circle.coe_inv, Circle.coe_inv_eq_conj]

private noncomputable def circlePolynomials : StarSubalgebra ℂ (X →ᵇ ℂ) where
  toSubalgebra := (circleAlgebra φ hφ).range
  star_mem' := star_mem_circleAlgebra_range φ hφ

private theorem circleCoordinate_mem (a : A) :
    circleCoordinate φ hφ a ∈ circlePolynomials φ hφ := by
  refine ⟨.single a 1,?_⟩
  ext x
  simp [circleAlgebra_apply]

include hφ in
/-- Character determination, including countably many phase coordinates on
a closed subspace of a countable product of circles. -/
theorem measure_ext_of_circle_moments [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (hsep : ∀ x y : X, x ≠ y → ∃ a, φ a x ≠ φ a y)
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a, (∫ x, (φ a x : ℂ) ∂μ) = ∫ x, (φ a x : ℂ) ∂ν) : μ = ν := by
  apply ext_of_forall_mem_subalgebra_integral_eq_of_polish
    (A := circlePolynomials φ hφ)
  · intro x y hne
    obtain ⟨a, ha⟩ := hsep x y hne
    use circleCoordinate φ hφ a
    simp only [StarSubalgebra.coe_toSubalgebra, StarSubalgebra.coe_map, Set.mem_image,
      SetLike.mem_coe, exists_exists_and_eq_and, ne_eq]
    exact ⟨⟨circleCoordinate φ hφ a,circleCoordinate_mem φ hφ a,rfl⟩,
      fun he => ha (Circle.coe_injective he)⟩
  · intro g hg
    change g ∈ (circleAlgebra φ hφ).range at hg
    obtain ⟨w,hw⟩ := hg
    rw [← hw]
    change (∫ x, circleAlgebra φ hφ w x ∂μ) = ∫ x, circleAlgebra φ hφ w x ∂ν
    simp only [circleAlgebra_apply]
    have hs (ρ : Measure X) [IsFiniteMeasure ρ] :
        (∫ x, w.coeff.sum (fun a z => z * (φ a x : ℂ)) ∂ρ) =
          w.coeff.sum (fun a z => ∫ x, z * (φ a x : ℂ) ∂ρ) :=
      integral_finsetSum _ (fun a _ => ((circleCoordinate φ hφ a).integrable ρ).const_mul _)
    rw [hs μ,hs ν]
    exact Finset.sum_congr rfl (fun a _ => by simp [integral_const_mul,h])

end
#print axioms measure_ext_of_circle_moments
end Green17.PhaseHaar
