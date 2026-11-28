module
public import Green17.HilbertUltraRepresentatives
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! Orthogonal primitive/decomposable splitting on each completed grade. -/
public section
open Set
open scoped InnerProductSpace
namespace Green17.HilbertUltra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

@[expose] def decomposables (S : Set H) : Submodule ℝ H :=
  (Submodule.span ℝ S).topologicalClosure

theorem split_primitive_decomposable (S : Set H) (x : H) :
    ∃ d ∈ decomposables S, ∃ p ∈ (decomposables S)ᗮ, x = d+p := by
  let D := decomposables S
  have hD : IsClosed (D : Set H) := by
    change IsClosed ((Submodule.span ℝ S).topologicalClosure : Set H)
    rw [Submodule.topologicalClosure_coe]
    exact isClosed_closure
  let : CompleteSpace D := hD.completeSpace_coe
  exact D.exists_add_mem_mem_orthogonal x

omit [CompleteSpace H] in
theorem primitive_inner_generator_zero (S : Set H) {x p : H}
    (hp : p ∈ (decomposables S)ᗮ) (hx : x ∈ S) : ⟪x,p⟫_ℝ = 0 := by
  exact ((decomposables S).mem_orthogonal p).mp hp x
    (Submodule.le_topologicalClosure _ (Submodule.subset_span hx))

#print axioms split_primitive_decomposable
end Green17.HilbertUltra
