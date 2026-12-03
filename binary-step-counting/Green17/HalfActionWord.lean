module
public import Green17.HalfActionRow

/-! The exact joint law of adaptive-process inputs before imposing any
success conditions. Chronological sampling and coordinatewise sampling agree. -/
public section
open scoped BigOperators
namespace Green17
open Classical

abbrev HalfAction (I S : Type*) := I → HalfSymbol S

@[expose] noncomputable def halfActionMass {I S : Type*} [Fintype I]
    (w : I → S → ℝ) (a : HalfAction I S) : ℝ :=
  ∏ i, halfSymbolMass (w i) (a i)

@[expose] def halfActionOutput {I S : Type*} {t : ℕ}
    (actions : Fin t → HalfAction I S) : I → Option S :=
  fun i => halfActionRow t (fun j => actions j i)

theorem halfActionMass_total {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (h1 : ∀ i, ∑ a, w i a = 1) :
    ∑ a : HalfAction I S, halfActionMass w a = 1 := by
  unfold halfActionMass
  exact wordProductMass_total _ (fun i => halfSymbolMass_total (w i) (h1 i))

theorem halfActionMass_nonneg {I S : Type*} [Fintype I]
    (w : I → S → ℝ) (hw : ∀ i a, 0 ≤ w i a) (a : HalfAction I S) :
    0 ≤ halfActionMass w a :=
  Finset.prod_nonneg fun i _ => mul_nonneg (by norm_num) (hw i (a i).2)

@[expose] def actionTranspose (I Z : Type*) (t : ℕ) :
    (Fin t → I → Z) ≃ (I → Fin t → Z) where
  toFun a i j := a j i
  invFun a j i := a i j
  left_inv _ := rfl
  right_inv _ := rfl

theorem halfActionOutput_expectation {I S : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S]
    (w : I → S → ℝ) (h1 : ∀ i, ∑ a, w i a = 1) (t : ℕ) (F : (I → Option S) → ℝ) :
    (∑ a : Fin t → HalfAction I S, (∏ j, halfActionMass w (a j)) * F (halfActionOutput a)) =
      ∑ o : I → Option S, (∏ i, halfOutputMass (w i) ((1/2)^t) (o i)) * F o := by
  let H (rows : I → Fin t → HalfSymbol S) :=
    (∏ i, ∏ j, halfSymbolMass (w i) (rows i j)) * F (fun i => halfActionRow t (rows i))
  rw [Fintype.sum_equiv (actionTranspose I (HalfSymbol S) t) _ H (fun a => by
      dsimp [H, actionTranspose, halfActionMass, halfActionOutput]
      rw [Finset.prod_comm]
      rfl)]
  unfold H
  rw [productWord_sum_pushforward (fun _ : I => halfActionRow t)
    (fun (i : I) (row : Fin t → HalfSymbol S) => ∏ j, halfSymbolMass (w i) (row j)) F]
  simp only [halfActionRow_mass _ (h1 _) _ _]

end Green17
#print axioms Green17.halfActionMass_total
#print axioms Green17.halfActionOutput_expectation
