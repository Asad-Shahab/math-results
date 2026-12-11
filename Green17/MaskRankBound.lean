module
public import Green17.AgreementRank
public import Green17.SwapReindex

/-! Numeric bounds for separated word approximations. -/
public section
open scoped BigOperators
namespace Green17

@[expose] def MaskRankLE {I S : Type*} [DecidableEq I]
    (r : ℕ) (m : Finset I) (f : (I → S) → ℂ) : Prop :=
  ∃ d ≤ r, MaskRank (K := Fin d) m f

theorem maskRank_index_equiv {I S K L : Type*} [DecidableEq I] [Fintype K] [Fintype L]
    (e : K ≃ L) (m : Finset I) (f : (I → S) → ℂ) (hf : MaskRank (K := K) m f) :
    MaskRank (K := L) m f := by
  obtain ⟨a,b,h⟩ := hf
  refine ⟨a ∘ e.symm,b ∘ e.symm,?_⟩
  intro x
  rw [h]
  apply Fintype.sum_equiv e
  intro k
  simp

theorem maskRankLE_zero {I S : Type*} [DecidableEq I] (r : ℕ) (m : Finset I) :
    MaskRankLE r m (fun _ : I → S => (0:ℂ)) := by
  refine ⟨0,Nat.zero_le _,fun _ => 0,fun _ => 0,?_⟩
  simp

theorem maskRankLE_one {I S : Type*} [DecidableEq I] (m : Finset I)
    (a : (↥m → S) → ℂ) (b : ({i : I // i ∉ m} → S) → ℂ) :
    MaskRankLE 1 m (fun x => a (maskWords m x).1 * b (maskWords m x).2) := by
  refine ⟨1,le_rfl,fun _ => a,fun _ => b,?_⟩
  simp

theorem maskRankLE_agreement_add {I S : Type*} [Fintype I] [DecidableEq I]
    (s t : Finset I) (r d : ℕ)
    (z : {i : I // i ∉ agreementMask s t} → S) (f g : (I → S) → ℂ)
    (hf : MaskRankLE r s f) (hg : MaskRankLE d t g) :
    MaskRankLE (r+d) (pullMask (agreementMask s t) s)
      (sliceMask (agreementMask s t) z (fun x => f x + g x)) := by
  obtain ⟨k,hk,hF⟩ := hf
  obtain ⟨l,hl,hG⟩ := hg
  have H := maskRank_agreement_add s t z f g hF hG
  exact ⟨k+l,Nat.add_le_add hk hl,maskRank_index_equiv finSumFinEquiv _ _ H⟩

end Green17
