module
public import Green17.PrimitiveMonomialMoments
public import Green17.ExactLinearWickStep

public section
open MeasureTheory Filter WithLp
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos
open HermiteProduct

variable {J ι : Type*} [Fintype ι] [DecidableEq ι]

/-- At grade one there are no positive lower-grade factorizations. -/
theorem degree_one_is_primitive {I : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
    (U : Ultrafilter I)
    (B : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) 1)) :
    HilbertUltra.familyClass _ U B ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U 1))ᗮ := by
  have h : lowerGradeGenerators ιs U 1 = ∅ := by
    ext x
    constructor
    · rintro ⟨p,q,hpq,hp,hq,_⟩
      omega
    · simp
  rw [h,HilbertUltra.decomposables,Submodule.span_empty]
  have hclosed : IsClosed (↑(⊥ : Submodule ℝ (GradeLimit ιs U 1)) : Set (GradeLimit ιs U 1)) := by
    simpa only [Submodule.bot_coe] using (isClosed_singleton (x := (0 : GradeLimit ιs U 1)))
  rw [hclosed.submodule_topologicalClosure_eq]
  apply (Submodule.mem_orthogonal _ _).2
  intro y hy
  have hy0 : y = 0 := by simpa using hy
  subst y
  simp

@[expose] noncomputable def constantLinearPrimitive (A : (Fin 1 → ι) → ℝ) :
    HilbertUltra.boundedFamilies (fun _ : Unit => symmetricGrade (ι := ι) 1) := by
  let a : symmetricGrade (ι := ι) 1 := ⟨toLp 2 A, symmetric_degree_one A⟩
  exact ⟨fun _ => a, ‖a‖, fun _ => le_rfl⟩

/-- The same covariance moment formula is exact for linear Gaussian chaoses. -/
theorem linear_reference_moment (A : J → (Fin 1 → ι) → ℝ) (L : List J) :
    (∫ x, (L.map (fun j => chaos (A j) x)).prod ∂std ι) =
      covarianceMonomialMoment (fun a b => ∑ w, A a w * A b w) L := by
  let U : Ultrafilter Unit := pure ()
  let B := fun j => constantLinearPrimitive (A j)
  have hK (a b : J) :
      primitiveListCovariance (fun _ : Unit => ι) U (fun _ => 1) B a b =
        ∑ w, A a w * A b w := by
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
  have h := primitive_monomial_mean_limit (fun _ : Unit => ι) U (fun _ : J => 1)
    (by exact fun _ => Nat.one_pos) B (fun j => degree_one_is_primitive _ U (B j)) L
  change Tendsto _ ((pure () : Ultrafilter Unit) : Filter Unit) _ at h
  rw [Ultrafilter.coe_pure] at h
  have h' := tendsto_nhds_unique h (tendsto_pure_nhds
    (fun _ : Unit => ∫ x, (L.map (fun j => chaos (A j) x)).prod ∂std ι) ())
  rw [← h']
  exact congrArg (fun K => covarianceMonomialMoment K L) (funext fun a => funext (hK a))

#print axioms linear_reference_moment
end Green17.SymmetricChaos
