module
public import Green17.ActiveSliceComposition
public import Green17.SwapStateReindex
public import Green17.OptimalWordRank

/-! Concrete ambient states and successful adaptive Schmidt updates. -/
public section
open scoped BigOperators
namespace Green17
open Classical

structure HalfSwapState (I S : Type) where
  memory : I → Option S
  split : Finset (HalfActive memory)
  approx : (HalfActive memory → S) → ℂ
  rankBudget : ℕ

namespace HalfSwapState

@[expose] def weights {I S : Type} (w : I → S → ℝ) (s : HalfSwapState I S) :
    HalfActive s.memory → S → ℝ := fun i => w i.val

@[expose] def target {I S : Type} (f : (I → S) → ℂ) (s : HalfSwapState I S) :
    (HalfActive s.memory → S) → ℂ := halfActiveSlice s.memory f

@[expose] def IsGood {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (C γ : ℝ)
    (s : HalfSwapState I S) (a : HalfAction I S) : Prop :=
  isGoodKeptHalfStep s.split (s.weights w) (s.target f) s.approx s.rankBudget C γ
    (halfActiveOutcome s.memory a)

/-- The actual state uses the certified top Schmidt approximation before
its residual swap is ever tested. The good event itself can remain
existential by weighted Eckart–Young. -/
@[expose] noncomputable def next {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (C γ : ℝ) (hw : ∀ i x, 0 < w i x)
    (s : HalfSwapState I S) (a : HalfAction I S) : HalfSwapState I S :=
  if IsGood w f C γ s a then
    let o := halfRemember s.memory a
    let R := halfActiveOutcome s.memory a
    let e := halfActiveStepEquiv s.memory a
    let m := e.finsetCongr (pullMask R.1 s.split)
    let G := Classical.choose (optimalMaskRank_certified m (fun i => w i.val)
      (halfActiveSlice o f) (fun i => hw i.val) (s.rankBudget+1))
    ⟨o,m,G,s.rankBudget+1⟩
  else s

theorem next_memory {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (C γ : ℝ) (hw : ∀ i x, 0 < w i x)
    (s : HalfSwapState I S) (a : HalfAction I S) (h : s.IsGood w f C γ a) :
    (next w f C γ hw s a).memory = halfRemember s.memory a := by
  rw [next,ite_eq_left h]

theorem next_rankBudget {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (C γ : ℝ) (hw : ∀ i x, 0 < w i x)
    (s : HalfSwapState I S) (a : HalfAction I S) (h : s.IsGood w f C γ a) :
    (next w f C γ hw s a).rankBudget = s.rankBudget+1 := by
  rw [next,ite_eq_left h]

theorem next_inequalities {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (C γ : ℝ) (hw : ∀ i x, 0 < w i x)
    (s : HalfSwapState I S) (a : HalfAction I S) (h : s.IsGood w f C γ a) :
    let s' := next w f C γ hw s a
    MaskRankLE (s.rankBudget+1) s'.split s'.approx ∧
    (γ^2/8)*wordL2Energy (s.weights w) (s.target f)/(C+γ^2/4+1) ≤
      wordL2Energy (s'.weights w) (s'.target f) ∧
    swapResidualPotential (s.weights w) (s.target f) s.approx C + γ^2/4 ≤
      swapResidualPotential (s'.weights w) (s'.target f) s'.approx C ∧
    wordL2Energy (s'.weights w) (fun x => s'.target f x-s'.approx x) ≤
      wordL2Energy (s'.weights w) (s'.target f) := by
  classical
  dsimp only
  rw [next,ite_eq_left h]
  let o := halfRemember s.memory a
  let R := halfActiveOutcome s.memory a
  let e := halfActiveStepEquiv s.memory a
  let H := Classical.choose h
  let v (i : ↥R.1) := w i.val.val
  let V (i : HalfActive o) := w i.val
  let F := sliceMask R.1 R.2 (s.target f)
  let F' := halfActiveSlice o f
  let H' (x : HalfActive o → S) := H ((wordReindex e).symm x)
  let m := e.finsetCongr (pullMask R.1 s.split)
  let opt := optimalMaskRank_certified m V F' (fun i => hw i.val) (s.rankBudget+1)
  let G := Classical.choose opt
  obtain ⟨hr,hE,hV,hD⟩ := Classical.choose_spec h
  obtain ⟨_,hGr,hGopt,hGe⟩ := Classical.choose_spec opt
  have hf : F' = fun x => F ((wordReindex e).symm x) :=
    funext fun x => (halfActiveSlice_step s.memory a f x).symm
  have hW : V = fun j => v (e.symm j) := rfl
  have hEnergy : wordL2Energy V F' = wordL2Energy v F := by
    rw [hW,hf,wordL2Energy_reindex e v F]
  have hPotential : swapResidualPotential V F' H' C = swapResidualPotential v F H C := by
    rw [hW,hf]
    exact swapResidualPotential_reindex e v F H C
  have hHr : MaskRankLE (s.rankBudget+1) m H' := maskRankLE_reindex e _ _ H hr
  have hGp : swapResidualPotential V F' H' C ≤ swapResidualPotential V F' G C := by
    unfold swapResidualPotential
    exact div_le_div_of_nonneg_right (sub_le_sub_left (hGopt H' hHr) _)
      (wordL2Energy_nonneg V F' (fun i x => (hw i.val x).le))
  exact ⟨hGr,hE.trans_eq hEnergy.symm,hV.trans (hPotential.symm.le.trans hGp),hGe⟩

theorem next_certified {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (C γ : ℝ) (hw : ∀ i x, 0 < w i x)
    (s : HalfSwapState I S) (a : HalfAction I S) (h : s.IsGood w f C γ a) :
    let s' := next w f C γ hw s a
    IsTopMaskSchmidt s'.split (s'.weights w) (s'.target f) s'.approx s'.rankBudget := by
  dsimp only
  rw [next,ite_eq_left h]
  let o := halfRemember s.memory a
  let R := halfActiveOutcome s.memory a
  let e := halfActiveStepEquiv s.memory a
  let m := e.finsetCongr (pullMask R.1 s.split)
  exact (Classical.choose_spec (optimalMaskRank_certified m (fun i : HalfActive o => w i.val)
    (halfActiveSlice o f) (fun i => hw i.val) (s.rankBudget+1))).1

theorem good_mass {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (C γ B : ℝ) (s : HalfSwapState I S)
    (hw : ∀ i a, 0 < w i a) (h1 : ∀ i, ∑ a, w i a = 1)
    (hC : 0 < C) (hγ : 0 < γ) (hB : 0 < B) (hf : ∀ x, ‖f x‖ ≤ B)
    (hE : 0 < wordL2Energy (s.weights w) (s.target f))
    (hr : MaskRankLE s.rankBudget s.split s.approx)
    (hD : wordL2Energy (s.weights w) (fun x => s.target f x-s.approx x) ≤
      wordL2Energy (s.weights w) (s.target f))
    (hbig : γ*wordL2Energy (s.weights w) (s.target f) ≤
      √(wordSwapEnergy (s.weights w) (fun x => s.target f x-s.approx x)
        (fun x => s.target f x-s.approx x))) :
    (γ^2/2)*((γ^2/8)*wordL2Energy (s.weights w) (s.target f)/((C+γ^2/4+1)*B^2)) ≤
    ∑ a : HalfAction I S, if s.IsGood w f C γ a then halfActionMass w a else 0 := by
  let Q (a : HalfAction (HalfActive s.memory) S) :=
    isGoodKeptHalfStep s.split (s.weights w) (s.target f) s.approx s.rankBudget C γ
      (asFinsetRestriction (oneHalfRestriction a))
  change _ ≤ ∑ a : HalfAction I S, if Q (fun i => a i.val) then halfActionMass w a else 0
  rw [halfAction_good_active_mass (fun i => (s.memory i).isNone = true) w h1 Q]
  exact swap_good_halfAction_mass s.split (s.weights w) (s.target f) s.approx s.rankBudget
    C γ B (fun i => hw i.val) (fun i => h1 i.val) hC hγ hB (fun _ => hf _) hE hr hD hbig

end HalfSwapState
end Green17
#print axioms Green17.HalfSwapState.next_inequalities
#print axioms Green17.HalfSwapState.good_mass
#print axioms Green17.HalfSwapState.next_certified
