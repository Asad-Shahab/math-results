module
public import Green17.ColoredTailRow
public import Green17.HalfActionRestriction

/-! Exact unconditional law of a fixed-time history followed by retention
on one chosen initial color class and independent further thinning. -/
public section
open scoped BigOperators
namespace Green17
open Classical

@[expose] def pairWordEquiv (I A B : Type*) : ((I → A) × (I → B)) ≃ (I → A × B) where
  toFun xy i := (xy.1 i,xy.2 i)
  invFun z := (fun i => (z i).1,fun i => (z i).2)
  left_inv _ := rfl
  right_inv z := funext fun i => Prod.eta _

theorem coloredTailWord_outcome_expectation {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (w : I → S → ℝ) (h1 : ∀ i, ∑ x, w i x = 1) (q p : ℝ) (side : Bool)
    (F : (I → Option S) → ℝ) :
    (∑ o : I → Option S, (∏ i, halfOutputMass (w i) q (o i)) *
      (∑ b : I → ColoredTail S, (∏ i, coloredTailMass (w i) p (b i)) *
        F (fun i => coloredTailApply side (o i) (b i)))) =
      ∑ r : I → Option S, (∏ i, halfOutputMass (w i) (q*(p/2)) (r i)) * F r := by
  let G (a : I → Option S × ColoredTail S) :=
    (∏ i, halfOutputMass (w i) q (a i).1 * coloredTailMass (w i) p (a i).2) *
      F (fun i => coloredTailApply side (a i).1 (a i).2)
  let H (a : (I → Option S) × (I → ColoredTail S)) :=
    ((∏ i, halfOutputMass (w i) q (a.1 i)) * (∏ i, coloredTailMass (w i) p (a.2 i))) *
      F (fun i => coloredTailApply side (a.1 i) (a.2 i))
  calc
    _ = ∑ a, H a := by
      rw [Fintype.sum_prod_type]
      simp only [H, Finset.mul_sum, mul_assoc]
    _ = ∑ a, G a := by
      apply Fintype.sum_equiv (pairWordEquiv I _ _)
      intro a
      dsimp only [H,G,pairWordEquiv,Equiv.coe_fn_mk]
      rw [Finset.prod_mul_distrib]
    _ = _ := by
      unfold G
      rw [productWord_sum_pushforward
        (fun (_ : I) (a : Option S × ColoredTail S) => coloredTailApply side a.1 a.2)
        (fun (i : I) (a : Option S × ColoredTail S) =>
          halfOutputMass (w i) q a.1 * coloredTailMass (w i) p a.2) F]
      simp only [coloredTailApply_mass _ _ _ (h1 _) _ _]

theorem coloredTail_after_history_expectation {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (w : I → S → ℝ) (h1 : ∀ i, ∑ x, w i x = 1) (t : ℕ) (p : ℝ) (side : Bool)
    (F : BernoulliRestriction I S → ℝ) :
    (∑ a : Fin t → HalfAction I S, (∏ j, halfActionMass w (a j)) *
      (∑ b : I → ColoredTail S, (∏ i, coloredTailMass (w i) p (b i)) *
        F (optionAsRestriction (fun i => coloredTailApply side (halfActionOutput a i) (b i))))) =
      ∑ r : BernoulliRestriction I S, bernoulliRestrictionMass ((1/2)^t*(p/2)) w r * F r := by
  rw [halfActionOutput_expectation w h1 t
    (fun o => ∑ b : I → ColoredTail S, (∏ i, coloredTailMass (w i) p (b i)) *
      F (optionAsRestriction (fun i => coloredTailApply side (o i) (b i))))]
  rw [coloredTailWord_outcome_expectation w h1 _ p side (fun r => F (optionAsRestriction r))]
  apply Fintype.sum_equiv (optionRestrictionEquiv I S)
  intro o
  change (∏ i, halfOutputMass (w i) ((1/2)^t*(p/2)) (o i)) * F (optionAsRestriction o) =
    bernoulliRestrictionMass ((1/2)^t*(p/2)) w (optionAsRestriction o) * F (optionAsRestriction o)
  rw [← halfOutputMass_restrictionAsOption, restrictionAsOption_optionAsRestriction]

end Green17
#print axioms Green17.coloredTailWord_outcome_expectation
#print axioms Green17.coloredTail_after_history_expectation
