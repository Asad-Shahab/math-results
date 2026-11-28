module
public import Green17.GaussianGramSeries

public section
open scoped InnerProductSpace
namespace Green17.SymmetricChaos

variable {J E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Apply the Gram transfer to an original minus residual variable. -/
theorem gramDifferenceSeries_hasSum_transfer (x : Bool ⊕ J → E) (y : Bool ⊕ J → F)
    (h : ∀ a b, ⟪x a,x b⟫_ℝ = ⟪y a,y b⟫_ℝ) (b : J → ℝ)
    (hx : HasSum (fun j => b j • x (.inr j)) (x (.inl true) - x (.inl false))) :
    HasSum (fun j => b j • y (.inr j)) (y (.inl true) - y (.inl false)) := by
  let p : Unit ⊕ J → E := Sum.elim (fun _ => x (.inl true) - x (.inl false)) (fun j => x (.inr j))
  let q : Unit ⊕ J → F := Sum.elim (fun _ => y (.inl true) - y (.inl false)) (fun j => y (.inr j))
  have hq (a b : Unit ⊕ J) : ⟪p a,p b⟫_ℝ = ⟪q a,q b⟫_ℝ := by
    cases a <;> cases b <;> simp only [p,q,Sum.elim_inl,Sum.elim_inr,inner_sub_left,inner_sub_right,h]
  exact gramSeries_hasSum_transfer p q hq b hx

#print axioms gramDifferenceSeries_hasSum_transfer
end Green17.SymmetricChaos
