module
public import Green17.HalfActionRestriction

/-! Unused entries of the ambient action do not change the law seen by
the current active coordinates. -/
public section
open scoped BigOperators
namespace Green17

theorem productWord_sum_marginal {I A : Type*} [Fintype I] [DecidableEq I]
    [Fintype A] (p : I → Prop) [DecidablePred p]
    (u : I → A → ℝ) (h1 : ∀ i, ∑ a, u i a = 1) (F : ({i // p i} → A) → ℝ) :
    (∑ a : I → A, (∏ i, u i (a i)) * F (fun i => a i.val)) =
      ∑ b : {i // p i} → A, (∏ i, u i.val (b i)) * F b := by
  let e := Equiv.sumCompl p
  let T := (wordReindex e).symm.trans (Equiv.sumArrowEquivProdArrow {i // p i} {i // ¬p i} A)
  let G (bc : ({i // p i} → A) × ({i // ¬p i} → A)) :=
    ((∏ i, u i.val (bc.1 i)) * (∏ i, u i.val (bc.2 i))) * F bc.1
  have hprod (a : I → A) :
      (∏ i, u i (a i)) = ∏ j : {i // p i} ⊕ {i // ¬p i}, u (e j) (a (e j)) := by
    exact Fintype.prod_equiv e.symm _ _ (fun i => by simp)
  rw [Fintype.sum_equiv T _ G (fun a => by
    rw [hprod, Fintype.prod_sum_type]
    rfl), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  have hmass := wordProductMass_total (fun i : {i // ¬p i} => u i.val) (fun i => h1 i.val)
  calc
    _ = ((∏ i : {i // p i}, u i.val (b i)) * F b) *
        ∑ c : {i // ¬p i} → A, ∏ i, u i.val (c i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      unfold G
      ring
    _ = _ := by rw [hmass, mul_one]

theorem halfAction_sum_active_marginal {I S : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] (p : I → Prop) [DecidablePred p]
    (w : I → S → ℝ) (h1 : ∀ i, ∑ a, w i a = 1) (F : HalfAction {i // p i} S → ℝ) :
    (∑ a : HalfAction I S, halfActionMass w a * F (fun i => a i.val)) =
      ∑ b : HalfAction {i // p i} S, halfActionMass (fun i => w i.val) b * F b :=
  productWord_sum_marginal p (fun i => halfSymbolMass (w i))
    (fun i => halfSymbolMass_total (w i) (h1 i)) F

/-- Used to lift a local active-coordinate success bound to the full
ambient random action space. -/
theorem halfAction_good_active_mass {I S : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] (p : I → Prop) [DecidablePred p]
    (w : I → S → ℝ) (h1 : ∀ i, ∑ a, w i a = 1)
    (Good : HalfAction {i // p i} S → Prop) [DecidablePred Good] :
    (∑ a : HalfAction I S, if Good (fun i => a i.val) then halfActionMass w a else 0) =
      ∑ b : HalfAction {i // p i} S, if Good b then halfActionMass (fun i => w i.val) b else 0 := by
  convert halfAction_sum_active_marginal p w h1 (fun b => if Good b then 1 else 0) using 1
  · apply Finset.sum_congr rfl
    intro a _
    split <;> simp [*]
  · apply Finset.sum_congr rfl
    intro a _
    split <;> simp [*]

end Green17
#print axioms Green17.productWord_sum_marginal
#print axioms Green17.halfAction_good_active_mass
