module
public import Green17.ColoredTailWord

/-! The raw-score branch continues without discarding a color class.
Independent first-freeze laws compose with exactly multiplicative density. -/
public section
open scoped BigOperators
namespace Green17
open Classical

theorem halfOutputMass_total {S : Type*} [Fintype S]
    (w : S → ℝ) (p : ℝ) (h1 : ∑ s, w s = 1) :
    ∑ a : Option S, halfOutputMass w p a = 1 := by
  rw [Fintype.sum_option]
  simp [halfOutputMass,← Finset.mul_sum,h1]

theorem halfOutputMass_or {S : Type*} [Fintype S] [DecidableEq S]
    (w : S → ℝ) (p q : ℝ) (h1 : ∑ s, w s = 1) (z : Option S) :
    (∑ a : Option S × Option S,
      if a.1.or a.2 = z then halfOutputMass w p a.1 * halfOutputMass w q a.2 else 0) =
      halfOutputMass w (p*q) z := by
  rw [Fintype.sum_prod_type,Fintype.sum_option]
  have hnone : (∑ b : Option S, if (none : Option S).or b = z then
      halfOutputMass w p none * halfOutputMass w q b else 0) =
      p * halfOutputMass w q z := by
    have h (b : Option S) : (none : Option S).or b = b := rfl
    simp only [h,halfOutputMass,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [hnone]
  have hsome (x : S) :
      (∑ b : Option S, if (some x).or b = z then halfOutputMass w p (some x)*halfOutputMass w q b else 0) =
      if some x = z then (1-p)*w x else 0 := by
    have hs (b : Option S) : (some x).or b = some x := rfl
    by_cases h : some x = z
    · simp only [hs,ite_eq_left h,← Finset.mul_sum,halfOutputMass_total w q h1,mul_one]
      rfl
    · simp only [hs,h,ite_false,Finset.sum_const_zero]
  simp_rw [hsome]
  cases z <;> simp [halfOutputMass] <;> ring

theorem uncoloredTailWord_expectation {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (w : I → S → ℝ) (h1 : ∀ i, ∑ x, w i x = 1) (p q : ℝ)
    (F : (I → Option S) → ℝ) :
    (∑ o : I → Option S, (∏ i, halfOutputMass (w i) p (o i)) *
      (∑ b : I → Option S, (∏ i, halfOutputMass (w i) q (b i)) *
        F (fun i => (o i).or (b i)))) =
      ∑ r : I → Option S, (∏ i, halfOutputMass (w i) (p*q) (r i)) * F r := by
  let G (a : I → Option S × Option S) :=
    (∏ i, halfOutputMass (w i) p (a i).1 * halfOutputMass (w i) q (a i).2) *
      F (fun i => (a i).1.or (a i).2)
  let H (a : (I → Option S) × (I → Option S)) :=
    ((∏ i, halfOutputMass (w i) p (a.1 i)) * (∏ i, halfOutputMass (w i) q (a.2 i))) *
      F (fun i => (a.1 i).or (a.2 i))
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
        (fun (_ : I) (a : Option S × Option S) => a.1.or a.2)
        (fun (i : I) (a : Option S × Option S) =>
          halfOutputMass (w i) p a.1 * halfOutputMass (w i) q a.2) F]
      simp only [halfOutputMass_or _ _ _ (h1 _) _]

theorem uncoloredTail_after_history_expectation {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (w : I → S → ℝ) (h1 : ∀ i, ∑ x, w i x = 1) (t : ℕ) (p : ℝ)
    (F : BernoulliRestriction I S → ℝ) :
    (∑ a : Fin t → HalfAction I S, (∏ j, halfActionMass w (a j)) *
      (∑ b : I → Option S, (∏ i, halfOutputMass (w i) p (b i)) *
        F (optionAsRestriction (fun i => (halfActionOutput a i).or (b i))))) =
      ∑ r : BernoulliRestriction I S, bernoulliRestrictionMass ((1/2)^t*p) w r * F r := by
  rw [halfActionOutput_expectation w h1 t
    (fun o => ∑ b : I → Option S, (∏ i, halfOutputMass (w i) p (b i)) *
      F (optionAsRestriction (fun i => (o i).or (b i))))]
  rw [uncoloredTailWord_expectation w h1 _ p (fun r => F (optionAsRestriction r))]
  apply Fintype.sum_equiv (optionRestrictionEquiv I S)
  intro o
  change (∏ i, halfOutputMass (w i) ((1/2)^t*p) (o i)) * F (optionAsRestriction o) =
    bernoulliRestrictionMass ((1/2)^t*p) w (optionAsRestriction o) * F (optionAsRestriction o)
  rw [← halfOutputMass_restrictionAsOption, restrictionAsOption_optionAsRestriction]

end Green17
#print axioms Green17.halfOutputMass_or
#print axioms Green17.uncoloredTail_after_history_expectation
