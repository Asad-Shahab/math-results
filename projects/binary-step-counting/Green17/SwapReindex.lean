module
public import Green17.NearSwapStep
public import Mathlib.Logic.Equiv.Fin.Basic

/-! The finite product laws and uniform swap masks are invariant under relabeling coordinates. -/

public section
open scoped BigOperators
namespace Green17

/-- Transport words along a relabeling of their coordinates. -/
@[expose] def wordReindex {I J S : Type*} (e : I ≃ J) : (I → S) ≃ (J → S) where
  toFun x j := x (e.symm j)
  invFun y i := y (e i)
  left_inv x := funext fun i => congrArg x (e.symm_apply_apply i)
  right_inv y := funext fun j => congrArg y (e.apply_symm_apply j)

@[simp] theorem wordReindex_apply {I J S : Type*} (e : I ≃ J) (x : I → S) (j : J) :
    wordReindex e x j = x (e.symm j) := rfl

@[simp] theorem wordReindex_symm_apply {I J S : Type*} (e : I ≃ J) (y : J → S) (i : I) :
    (wordReindex e).symm y i = y (e i) := rfl

/-- The coordinate product is unchanged under simultaneous reindexing of weights and words. -/
theorem wordReindex_prod {I J S M : Type*} [Fintype I] [Fintype J] [CommMonoid M]
    (e : I ≃ J) (w : I → S → M) (x : I → S) :
    (∏ j, w (e.symm j) (wordReindex e x j)) = ∏ i, w i (x i) := by
  symm
  apply Fintype.prod_equiv e
  intro i
  simp

theorem exchange_wordReindex {I J S : Type*} [DecidableEq I] [DecidableEq J]
    (e : I ≃ J) (m : Finset I) (x y : I → S) :
    exchange (e.finsetCongr m) (wordReindex e x) (wordReindex e y) =
      wordReindex e (exchange m x y) := by
  funext j
  have hm : j ∈ e.finsetCongr m ↔ e.symm j ∈ m := by
    rw [Equiv.finsetCongr_apply, Finset.mem_map]
    constructor
    · rintro ⟨i, hi, he⟩
      simpa [← he] using hi
    · intro hj
      exact ⟨e.symm j, hj, e.apply_symm_apply j⟩
  simp only [exchange, wordReindex_apply, hm]

theorem finiteWeightedInner_equiv {A B : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) (w : A → ℝ) (f g : A → ℂ) :
    finiteWeightedInner (fun b => w (e.symm b)) (fun b => f (e.symm b)) (fun b => g (e.symm b)) =
      finiteWeightedInner w f g := by
  symm
  unfold finiteWeightedInner
  apply Fintype.sum_equiv e
  intro a
  simp

theorem finiteWeightedInner_wordReindex {I J S : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype S]
    (e : I ≃ J) (w : I → S → ℝ) (f g : (I → S) → ℂ) :
    finiteWeightedInner (fun y : J → S => ∏ j, w (e.symm j) (y j))
      (fun y => f ((wordReindex e).symm y)) (fun y => g ((wordReindex e).symm y)) =
    finiteWeightedInner (fun x : I → S => ∏ i, w i (x i)) f g := by
  symm
  unfold finiteWeightedInner
  apply Fintype.sum_equiv (wordReindex e)
  intro x
  simp only [Equiv.symm_apply_apply, wordReindex_prod]

/-- Weighted inner-product transport also works with coordinate-dependent alphabets. -/
theorem finiteWeightedInner_depWordReindex {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : I ≃ J) (S : J → Type*) [∀ j, Fintype (S j)]
    (w : (j : J) → S j → ℝ) (f g : ((j : J) → S j) → ℂ) :
    finiteWeightedInner (fun x : (i : I) → S (e i) => ∏ i, w (e i) (x i))
      (fun x => f (Equiv.piCongrLeft S e x)) (fun x => g (Equiv.piCongrLeft S e x)) =
    finiteWeightedInner (fun y : (j : J) → S j => ∏ j, w j (y j)) f g := by
  unfold finiteWeightedInner
  apply Fintype.sum_equiv (Equiv.piCongrLeft S e)
  intro x
  have hw : (∏ i, w (e i) (x i)) = ∏ j, w j (Equiv.piCongrLeft S e x j) := by
    apply Fintype.prod_equiv e
    intro i
    rw [Equiv.piCongrLeft_apply_apply]
  simp only [hw]

theorem wordL2Energy_reindex {I J S : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype S]
    (e : I ≃ J) (w : I → S → ℝ) (f : (I → S) → ℂ) :
    wordL2Energy (fun j => w (e.symm j)) (fun y => f ((wordReindex e).symm y)) =
      wordL2Energy w f := by
  symm
  unfold wordL2Energy
  apply Fintype.sum_equiv (wordReindex e)
  intro x
  simp only [Equiv.symm_apply_apply, wordReindex_prod]

/-- A fixed-mask contribution is invariant, including its real normalization. -/
theorem maskEnergy_reindex {I J S : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype S]
    (e : I ≃ J) (m : Finset I) (w : I → S → ℝ) (f g : (I → S) → ℂ) :
    maskEnergy (e.finsetCongr m) (fun j => w (e.symm j))
      (fun y => f ((wordReindex e).symm y)) (fun y => g ((wordReindex e).symm y)) =
        maskEnergy m w f g := by
  apply Complex.ofReal_injective
  rw [← fixedMask_repeated_eq_energy, ← fixedMask_repeated_eq_energy]
  symm
  apply Fintype.sum_equiv (Equiv.prodCongr (wordReindex e) (wordReindex e))
  intro p
  simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.symm_apply_apply, wordReindex_prod, exchange_wordReindex]

/-- Uniform mask averaging is invariant under any coordinate equivalence. -/
theorem wordSwapEnergy_reindex {I J S : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype S]
    (e : I ≃ J) (w : I → S → ℝ) (f g : (I → S) → ℂ) :
    wordSwapEnergy (fun j => w (e.symm j))
      (fun y => f ((wordReindex e).symm y)) (fun y => g ((wordReindex e).symm y)) =
        wordSwapEnergy w f g := by
  unfold wordSwapEnergy
  rw [← Fintype.card_congr e.finsetCongr]
  congr 1
  symm
  apply Fintype.sum_equiv e.finsetCongr
  intro m
  exact (maskEnergy_reindex e m w f g).symm

/-- Identify the first one-coordinate block and the remainder with the successor dimension. -/
@[expose] def finOneSumSucc (n : ℕ) : Fin 1 ⊕ Fin n ≃ Fin (n + 1) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))

@[simp] theorem finOneSumSucc_inl (n : ℕ) (i : Fin 1) :
    finOneSumSucc n (Sum.inl i) = 0 := by
  apply Fin.ext
  simp [finOneSumSucc, finSumFinEquiv_apply_left, finCongr_apply]

@[simp] theorem finOneSumSucc_inr (n : ℕ) (i : Fin n) :
    finOneSumSucc n (Sum.inr i) = i.succ := by
  apply Fin.ext
  simp [finOneSumSucc, finSumFinEquiv_apply_right, finCongr_apply]

end Green17
