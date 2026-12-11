module
public import Green17.AgreementMasks

/-! Rank-sum structure survives restriction to the matching parts of two
consecutive partitions. -/
public section
open scoped BigOperators
namespace Green17

/-- Being a sum of rank-one terms across one specified partition. -/
@[expose] def MaskRank {I S K : Type*} [DecidableEq I] [Fintype K]
    (m : Finset I) (f : (I → S) → ℂ) : Prop :=
  ∃ (a : K → (↥m → S) → ℂ) (b : K → ({i : I // i ∉ m} → S) → ℂ),
    ∀ x, f x = ∑ k, a k (maskWords m x).1 * b k (maskWords m x).2

theorem maskRank_add {I S K L : Type*} [DecidableEq I] [Fintype K] [Fintype L]
    (m : Finset I) (f g : (I → S) → ℂ)
    (hf : MaskRank (K := K) m f) (hg : MaskRank (K := L) m g) :
    MaskRank (K := K ⊕ L) m (fun x => f x + g x) := by
  obtain ⟨a,b,ha⟩ := hf
  obtain ⟨c,d,hc⟩ := hg
  refine ⟨Sum.elim a c, Sum.elim b d, ?_⟩
  intro x
  dsimp only
  rw [Fintype.sum_sum_type, ha, hc]
  rfl

/-- Pull back the partition to the coordinates in a surviving mask. -/
@[expose] def pullMask {I : Type*} [DecidableEq I] (keep m : Finset I) : Finset ↥keep :=
  Finset.univ.filter fun i => i.1 ∈ m

@[simp] theorem mem_pullMask {I : Type*} [DecidableEq I]
    (keep m : Finset I) (i : ↥keep) : i ∈ pullMask keep m ↔ i.1 ∈ m := by simp [pullMask]

@[expose] def sliceMask {I S : Type*} [DecidableEq I] (keep : Finset I)
    (z : {i : I // i ∉ keep} → S) (f : (I → S) → ℂ) (x : ↥keep → S) : ℂ :=
  f ((maskWords keep).symm (x,z))

/-- Restriction preserves any existing low-rank sum across the induced split. -/
theorem maskRank_restrict {I S K : Type*} [DecidableEq I] [Fintype K]
    (m keep : Finset I) (z : {i : I // i ∉ keep} → S) (f : (I → S) → ℂ)
    (hf : MaskRank (K := K) m f) :
    MaskRank (K := K) (pullMask keep m) (sliceMask keep z f) := by
  obtain ⟨a,b,h⟩ := hf
  let liftIn (x : ↥(pullMask keep m) → S) (i : ↥m) :=
    if hi : i.1 ∈ keep then x ⟨⟨i.1,hi⟩,(mem_pullMask keep m _).2 i.2⟩ else z ⟨i.1,hi⟩
  let liftOut (x : {i : ↥keep // i ∉ pullMask keep m} → S) (i : {i : I // i ∉ m}) :=
    if hi : i.1 ∈ keep then x ⟨⟨i.1,hi⟩,fun hm => i.2 ((mem_pullMask keep m _).1 hm)⟩
      else z ⟨i.1,hi⟩
  refine ⟨fun k x => a k (liftIn x),fun k x => b k (liftOut x),?_⟩
  intro x
  unfold sliceMask
  rw [h]
  have hI : liftIn (maskWords (pullMask keep m) x).1 =
        (maskWords m ((maskWords keep).symm (x,z))).1 := by
    funext i
    by_cases hi : i.1 ∈ keep <;> simp [liftIn,maskWords,hi]
  have hO : liftOut (maskWords (pullMask keep m) x).2 =
        (maskWords m ((maskWords keep).symm (x,z))).2 := by
    funext i
    by_cases hi : i.1 ∈ keep <;> simp [liftOut,maskWords,hi]
  dsimp only
  rw [hI,hO]

/-- The old and next partitions induce the same split on their agreement mask. -/
theorem pullMask_agreement_eq {I : Type*} [Fintype I] [DecidableEq I] (s t : Finset I) :
    pullMask (agreementMask s t) s = pullMask (agreementMask s t) t := by
  ext i
  rw [mem_pullMask,mem_pullMask]
  exact (mem_agreementMask s t i.1).1 i.2

/-- Products across the two consecutive partitions can be added after
restriction at no additional rank cost beyond their original lengths. -/
theorem maskRank_agreement_add {I S K L : Type*} [Fintype I] [DecidableEq I]
    [Fintype K] [Fintype L] (s t : Finset I)
    (z : {i : I // i ∉ agreementMask s t} → S) (f g : (I → S) → ℂ)
    (hf : MaskRank (K := K) s f) (hg : MaskRank (K := L) t g) :
    MaskRank (K := K ⊕ L) (pullMask (agreementMask s t) s)
      (sliceMask (agreementMask s t) z (fun x => f x + g x)) := by
  have hf' := maskRank_restrict s (agreementMask s t) z f hf
  have hg' := maskRank_restrict t (agreementMask s t) z g hg
  rw [← pullMask_agreement_eq s t] at hg'
  exact maskRank_add _ _ _ hf' hg'

end Green17
