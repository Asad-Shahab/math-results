module
public import Green17.ConcatGradeLimit

public section
open Filter Set
open scoped Topology InnerProductSpace
namespace Green17.SymmetricChaos

variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
variable (ιn : ℕ → Type*) [∀ i, Fintype (ιn i)] [∀ i, DecidableEq (ιn i)]

theorem concatLimit_mem_closed_span
    (S : ∀ d, Submodule ℝ (GradeLimit ιn U d))
    (step : ∀ p q, 0 < p → 0 < q → ∀ (a : GradeLimit ιn U p) (b : GradeLimit ιn U q),
      a ∈ S p → b ∈ S q → concatLimit U hU ιn a b ∈ S (p+q))
    (p q : ℕ) (hp : 0 < p) (hq : 0 < q)
    (a : GradeLimit ιn U p) (b : GradeLimit ιn U q)
    (ha : a ∈ (S p).topologicalClosure) (hb : b ∈ (S q).topologicalClosure) :
    concatLimit U hU ιn a b ∈ (S (p+q)).topologicalClosure := by
  let f : GradeLimit ιn U p × GradeLimit ιn U q → GradeLimit ιn U (p+q) :=
    fun ab => concatLimit U hU ιn ab.1 ab.2
  have hclosed : IsClosed (f ⁻¹' ((S (p+q)).topologicalClosure : Set (GradeLimit ιn U (p+q)))) :=
    (S (p+q)).isClosed_topologicalClosure.preimage (continuous_concatLimit U hU ιn)
  have hs : ((S p : Set (GradeLimit ιn U p)) ×ˢ (S q : Set (GradeLimit ιn U q))) ⊆
      f ⁻¹' ((S (p+q)).topologicalClosure : Set (GradeLimit ιn U (p+q))) := by
    intro ab hab
    exact Submodule.le_topologicalClosure _ (step p q hp hq ab.1 ab.2 hab.1 hab.2)
  change (a,b) ∈ f ⁻¹' ((S (p+q)).topologicalClosure : Set (GradeLimit ιn U (p+q)))
  apply closure_minimal hs hclosed
  rw [closure_prod_eq]
  exact ⟨ha,hb⟩

/-- The only inputs to the density induction are primitive membership and
stability under top products at positive degrees. No graded basis is assumed. -/
theorem primitive_stable_submodules_dense
    (S : ∀ d, Submodule ℝ (GradeLimit ιn U d))
    (primitive : ∀ d, 0 < d → ∀ a ∈ (HilbertUltra.decomposables (lowerGradeGenerators ιn U d))ᗮ,
      a ∈ S d)
    (step : ∀ p q, 0 < p → 0 < q → ∀ (a : GradeLimit ιn U p) (b : GradeLimit ιn U q),
      a ∈ S p → b ∈ S q → concatLimit U hU ιn a b ∈ S (p+q))
    (d : ℕ) (hd : 0 < d) (v : GradeLimit ιn U d) :
    v ∈ (S d).topologicalClosure := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    obtain ⟨a,ha,b,hb,rfl⟩ := grade_split ιn U d v
    apply Submodule.add_mem _
    · have hh : Submodule.span ℝ (lowerGradeGenerators ιn U d) ≤ (S d).topologicalClosure := by
        apply Submodule.span_le.2
        rintro w ⟨p,q,he,hp,hq,P,Q,rfl⟩
        subst d
        change gradeClass ιn U (p+q) (concatFamilies ιn P Q) ∈ (S (p+q)).topologicalClosure
        rw [← concatLimit_class U hU]
        refine concatLimit_mem_closed_span U hU ιn S step p q hp hq _ _ ?_ ?_
        · exact ih p (by omega) hp _
        · exact ih q (by omega) hq _
      exact (Submodule.topologicalClosure_minimal _ hh (S d).isClosed_topologicalClosure) ha
    · exact Submodule.le_topologicalClosure _ (primitive d hd b hb)

#print axioms primitive_stable_submodules_dense
end Green17.SymmetricChaos
