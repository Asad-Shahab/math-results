module
public import Green17.HalfSwapTrajectory

/-! The split labels of surviving coordinates always come from the
initial ambient coloring, not from a fresh conditional draw. -/
public section
open scoped BigOperators
namespace Green17
namespace HalfSwapState

@[expose] def initial {I S : Type} [Fintype I] (color : I → Bool) : HalfSwapState I S where
  memory := fun _ => none
  split := boolKeptFinset (fun i => color i.val)
  approx := fun _ => 0
  rankBudget := 0

@[expose] def TracksColors {I S : Type} [DecidableEq I] (color : I → Bool)
    (s : HalfSwapState I S) : Prop :=
  ∀ i : HalfActive s.memory, i ∈ s.split ↔ color i.val = true

theorem initial_tracksColors {I S : Type} [Fintype I] [DecidableEq I] (color : I → Bool) :
    TracksColors color (initial (S := S) color) := by
  intro i
  exact mem_boolKeptFinset _ i

theorem next_tracksColors {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (C γ : ℝ) (hw : ∀ i x, 0 < w i x)
    (s : HalfSwapState I S) (a : HalfAction I S) (h : s.IsGood w f C γ a)
    (color : I → Bool) (hs : s.TracksColors color) :
    (next w f C γ hw s a).TracksColors color := by
  rw [next,ite_eq_left h]
  intro j
  let e := halfActiveStepEquiv s.memory a
  change j ∈ e.finsetCongr (pullMask (halfActiveOutcome s.memory a).1 s.split) ↔ _
  rw [mem_equiv_finsetCongr_iff, mem_pullMask]
  exact hs (e.symm j).val

@[expose] def initialActiveEquiv {I : Type*} {S : Type*} :
    I ≃ HalfActive (fun _ : I => (none : Option S)) where
  toFun i := ⟨i,rfl⟩
  invFun i := i.val
  left_inv _ := rfl
  right_inv _ := rfl

theorem initial_target {I S : Type} [Fintype I]
    (f : (I → S) → ℂ) (color : I → Bool)
    (x : HalfActive (initial (S := S) color).memory → S) :
    (initial color).target f x = f ((wordReindex initialActiveEquiv).symm x) := by
  unfold target halfActiveSlice maskSlice
  rfl

theorem initial_energy {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (color : I → Bool) :
    wordL2Energy ((initial color).weights w) ((initial color).target f) = wordL2Energy w f := by
  rw [funext (initial_target f color)]
  exact wordL2Energy_reindex initialActiveEquiv w f

theorem initial_swap {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (color : I → Bool) :
    wordSwapEnergy ((initial color).weights w) ((initial color).target f) ((initial color).target f) =
      wordSwapEnergy w f f := by
  rw [funext (initial_target f color)]
  exact wordSwapEnergy_reindex initialActiveEquiv w f f

end HalfSwapState
end Green17
#print axioms Green17.HalfSwapState.next_tracksColors
#print axioms Green17.HalfSwapState.initial_energy
#print axioms Green17.HalfSwapState.initial_swap
