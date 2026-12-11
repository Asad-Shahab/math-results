module
public import Green17.AmbientGaussianRestriction
public import Green17.GaussianCoordinateL2

public section
open MeasureTheory Filter
namespace Green17.SymmetricChaos
open HermiteProduct

@[expose] def ambientSingletonExpression (n : ℕ) : AmbientWickExpression where
  J := Unit
  idx := fun _ => n
  terms := [(1,[()])]

theorem ambientSingletonExpression_eval {I : Type*} (S : I → Type*)
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (U : Ultrafilter I) (D : ℕ → ℕ) (B : ∀ n, GradeFamilies S (D n))
    (n : ℕ) (x : ℕ → ℝ) :
    (ambientSingletonExpression n).eval S U D B x = x n := by
  simp [ambientSingletonExpression,AmbientWickExpression.eval,wickLinearEval,covarianceWick_cons]

theorem ambientSingletonExpression_physical {I : Type*} (S : I → Type*)
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (D : ℕ → ℕ) (B : ∀ n, GradeFamilies S (D n)) (n : ℕ) (i : I) :
    (ambientSingletonExpression n).physical S D B i =
      chaosL2 ((B n).val i).val.ofLp := by
  classical
  let tag (_ : Fin (D n)) : Fin 1 := 0
  let e (j : Fin 1) : Fin (D n) ≃ {x // tag x = j} :=
    (Equiv.subtypeUnivEquiv fun _ => Subsingleton.elim _ _).symm
  have he := chaosL2_literalTensor_eq_canonical tag (fun _ => D n) e
    (fun _ => ((B n).val i).val.ofLp)
  have hT : literalTensorOfArrays tag (fun _ => D n) e
    (fun _ => ((B n).val i).val.ofLp) = ((B n).val i).val.ofLp := by
    funext w
    simp [literalTensorOfArrays,labeledTensor,e,Equiv.subtypeUnivEquiv]
    rfl
  rw [hT] at he
  unfold ambientSingletonExpression AmbientWickExpression.physical
  simp only [canonicalWickLinear,one_smul,add_zero,canonicalListWickL2]
  exact he.symm

#print axioms ambientSingletonExpression_physical
#print axioms ambientSingletonExpression_eval
end Green17.SymmetricChaos
