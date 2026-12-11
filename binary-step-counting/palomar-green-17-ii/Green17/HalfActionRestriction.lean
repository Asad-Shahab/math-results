module
public import Green17.HalfActionWord
public import Green17.BernoulliOverlapEvent

/-! Identify the outcome of a full ambient action history with the
joint Bernoulli kept mask and the independent frozen letters. -/
public section
open scoped BigOperators
namespace Green17
open Classical

@[expose] def optionOutsideLetter {S : Type*} (o : Option S) (h : ¬o.isNone = true) : S :=
  match o with
  | none => False.elim (h rfl)
  | some a => a

theorem optionOutsideLetter_of_some {S : Type*} {o : Option S} {a : S}
    (h : ¬o.isNone = true) (e : o = some a) : optionOutsideLetter o h = a := by
  subst o
  rfl

@[expose] def restrictionAsOption {I S : Type*} (a : BernoulliRestriction I S) : I → Option S :=
  fun i => if h : a.1 i = true then none else some (a.2 ⟨i,h⟩)

@[expose] def optionAsRestriction {I S : Type*} (o : I → Option S) : BernoulliRestriction I S :=
  ⟨fun i => (o i).isNone, fun i => optionOutsideLetter (o i.val) i.property⟩

theorem restrictionAsOption_optionAsRestriction {I S : Type*} (o : I → Option S) :
    restrictionAsOption (optionAsRestriction o) = o := by
  funext i
  cases h : o i with
  | none => simp [restrictionAsOption,optionAsRestriction,h]
  | some z =>
    have hn : ¬(o i).isNone = true := by simp [h]
    change (if hq : (o i).isNone = true then none else some (optionOutsideLetter (o i) hq)) = some z
    rw [dite_eq_right hn]
    exact congrArg some (optionOutsideLetter_of_some hn h)

theorem restrictionAsOption_injective {I S : Type*} :
    Function.Injective (restrictionAsOption (I := I) (S := S)) := by
  rintro ⟨b,z⟩ ⟨c,y⟩ H
  have hbc : b = c := by
    funext i
    have h := congrArg Option.isNone (congrFun H i)
    cases hb : b i <;> cases hc : c i <;> simp_all [restrictionAsOption]
  subst c
  have hzy : z = y := by
    funext i
    have h := congrFun H i.val
    simpa [restrictionAsOption,i.property] using h
  subst y
  rfl

@[expose] def optionRestrictionEquiv (I S : Type*) : (I → Option S) ≃ BernoulliRestriction I S where
  toFun := optionAsRestriction
  invFun := restrictionAsOption
  left_inv := restrictionAsOption_optionAsRestriction
  right_inv _ := restrictionAsOption_injective (restrictionAsOption_optionAsRestriction _)

theorem halfOutputMass_restrictionAsOption {I S : Type*}
    [Fintype I] [DecidableEq I] (w : I → S → ℝ) (k : ℝ) (a : BernoulliRestriction I S) :
    (∏ i, halfOutputMass (w i) k (restrictionAsOption a i)) =
      bernoulliRestrictionMass k w a := by
  let E := Equiv.sumCompl (fun i : I => a.1 i = true)
  let v (i : I) := if h : a.1 i = true then 1 else w i (a.2 ⟨i,h⟩)
  have H : (∏ i, v i) = ∏ j : {i : I // ¬a.1 i = true}, w j.val (a.2 j) := by
    rw [Fintype.prod_equiv E.symm _ (fun j => v (E j)) (fun i => by simp), Fintype.prod_sum_type]
    have h₁ (i : {i : I // a.1 i = true}) : v (E (Sum.inl i)) = 1 := by
      simp [v,E,i.property]
    have h₂ (i : {i : I // ¬a.1 i = true}) : v (E (Sum.inr i)) = w i.val (a.2 i) := by
      simp [v,E,i.property]
    simp only [h₁,h₂,Finset.prod_const_one,one_mul]
  rw [bernoulliRestrictionMass, ← H, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : a.1 i = true <;> simp [restrictionAsOption,halfOutputMass,v,h]

theorem halfAction_restriction_expectation {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (w : I → S → ℝ) (h1 : ∀ i, ∑ a, w i a = 1) (t : ℕ)
    (F : BernoulliRestriction I S → ℝ) :
    (∑ a : Fin t → HalfAction I S, (∏ j, halfActionMass w (a j)) *
      F (optionAsRestriction (halfActionOutput a))) =
      ∑ r : BernoulliRestriction I S, bernoulliRestrictionMass ((1/2)^t) w r * F r := by
  rw [halfActionOutput_expectation w h1 t (fun o => F (optionAsRestriction o))]
  apply Fintype.sum_equiv (optionRestrictionEquiv I S)
  intro o
  change (∏ i, halfOutputMass (w i) ((1/2)^t) (o i)) * F (optionAsRestriction o) =
    bernoulliRestrictionMass ((1/2)^t) w (optionAsRestriction o) * F (optionAsRestriction o)
  rw [← halfOutputMass_restrictionAsOption, restrictionAsOption_optionAsRestriction]

end Green17
#print axioms Green17.restrictionAsOption_injective
#print axioms Green17.halfOutputMass_restrictionAsOption
#print axioms Green17.halfAction_restriction_expectation
