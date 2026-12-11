module
public import Green17.AmbientWickExpression
public import Green17.PrimitiveFiniteForm

public section
open MeasureTheory Filter
open scoped BigOperators
namespace Green17.SymmetricChaos

variable {I : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]

def AmbientWickExpression.zero : AmbientWickExpression where
  J := Fin 0
  idx := Fin.elim0
  terms := []

theorem AmbientWickExpression.zero_physical (D : ℕ → ℕ)
    (B : ∀ j, GradeFamilies ιs (D j)) (i : I) :
    AmbientWickExpression.zero.physical ιs D B i = 0 := by
  unfold AmbientWickExpression.physical AmbientWickExpression.zero
  rfl

theorem AmbientWickExpression.zero_eval (U : Ultrafilter I) (D : ℕ → ℕ)
    (B : ∀ j, GradeFamilies ιs (D j)) (x : ℕ → ℝ) :
    AmbientWickExpression.zero.eval ιs U D B x = 0 := by
  unfold AmbientWickExpression.eval AmbientWickExpression.zero
  rfl

def AmbientWickExpression.add (A B : AmbientWickExpression) : AmbientWickExpression where
  J := A.J ⊕ B.J
  idx := Sum.elim A.idx B.idx
  terms := wickTermsMap Sum.inl A.terms ++ wickTermsMap Sum.inr B.terms

noncomputable def AmbientWickExpression.scale (c : ℝ) (A : AmbientWickExpression) : AmbientWickExpression :=
  { A with terms := A.terms.map fun (a,L) => (c*a,L) }

theorem AmbientWickExpression.add_physical (D : ℕ → ℕ)
    (B : ∀ j, GradeFamilies ιs (D j)) (i : I) (A C : AmbientWickExpression) :
    (A.add C).physical ιs D B i = A.physical ιs D B i + C.physical ιs D B i := by
  unfold AmbientWickExpression.physical AmbientWickExpression.add
  rw [canonicalWickLinear_append,canonicalWickLinear_map,canonicalWickLinear_map]
  rfl

theorem AmbientWickExpression.add_eval (U : Ultrafilter I) (D : ℕ → ℕ)
    (B : ∀ j, GradeFamilies ιs (D j)) (x : ℕ → ℝ) (A C : AmbientWickExpression) :
    (A.add C).eval ιs U D B x = A.eval ιs U D B x + C.eval ιs U D B x := by
  unfold AmbientWickExpression.eval AmbientWickExpression.add
  rw [wickLinearEval_append,wickLinearEval_map,wickLinearEval_map]
  rfl

theorem wickLinearEval_scale_terms {J : Type*} (K : J → J → ℝ) (z : J → ℝ)
    (c : ℝ) (T : WickLinearCombination J) :
    wickLinearEval K z (T.map fun (a,L) => (c*a,L)) = c * wickLinearEval K z T := by
  induction T with
  | nil => simp [wickLinearEval]
  | cons t T ih =>
    obtain ⟨a,L⟩ := t
    change (c*a) * covarianceWick K z L + wickLinearEval K z (T.map fun (a,L) => (c*a,L)) =
      c * (a * covarianceWick K z L + wickLinearEval K z T)
    rw [ih]
    ring

theorem AmbientWickExpression.scale_physical (D : ℕ → ℕ)
    (B : ∀ j, GradeFamilies ιs (D j)) (i : I) (c : ℝ) (A : AmbientWickExpression) :
    (A.scale c).physical ιs D B i = c • A.physical ιs D B i :=
  canonicalWickLinear_smul_terms ιs (D ∘ A.idx) _ i c A.terms

theorem AmbientWickExpression.scale_eval (U : Ultrafilter I) (D : ℕ → ℕ)
    (B : ∀ j, GradeFamilies ιs (D j)) (x : ℕ → ℝ) (c : ℝ) (A : AmbientWickExpression) :
    (A.scale c).eval ιs U D B x = c * A.eval ιs U D B x :=
  wickLinearEval_scale_terms _ _ c A.terms

#print axioms AmbientWickExpression.add_eval
end Green17.SymmetricChaos
