module
public import Green17.MaskPeel

/-! Each new independent uniform partition gives a uniform agreement mask
with the current partition. -/
public section
open scoped BigOperators
namespace Green17

/-- Keep the coordinates receiving the same side in the two partitions. -/
@[expose] def agreementMask {I : Type*} [Fintype I] [DecidableEq I]
    (s t : Finset I) : Finset I :=
  (s ∩ t) ∪ ((Finset.univ \ s) ∩ (Finset.univ \ t))

theorem mem_agreementMask {I : Type*} [Fintype I] [DecidableEq I]
    (s t : Finset I) (i : I) :
    i ∈ agreementMask s t ↔ (i ∈ s ↔ i ∈ t) := by
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [agreementMask, hs, ht]

theorem agreementMask_involutive {I : Type*} [Fintype I] [DecidableEq I] (s : Finset I) :
    Function.Involutive (agreementMask s) := by
  intro t
  ext i
  by_cases hs : i ∈ s <;> simp only [mem_agreementMask, hs, true_iff, false_iff, not_not]

/-- An independent uniform new partition induces an exactly uniform
agreement submask, regardless of the current partition. -/
theorem agreementMask_uniform {I A : Type*} [Fintype I] [DecidableEq I] [AddCommMonoid A]
    (s : Finset I) (f : Finset I → A) :
    (∑ t, f (agreementMask s t)) = ∑ t, f t :=
  Fintype.sum_equiv ((agreementMask_involutive s).toPerm _) _ _ (fun _ => rfl)

end Green17
