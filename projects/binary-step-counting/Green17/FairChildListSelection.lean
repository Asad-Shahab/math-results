module
public import Green17.FairChildMaskLaw
public import Green17.FiniteListChoice
public import Green17.BiasedNearPairTransfer

/-! A randomized fair-child shortlist test can be derandomized to a
single candidate at every child mask. -/
public section
open scoped BigOperators
namespace Green17
namespace FairChildMaskLaw
open Classical

@[expose] def childOf {I : Type*} (parent a : I → Bool) : Prop :=
  ∀ i, a i = true → parent i = true

private theorem wordMass_zero_of_not_child {I : Type*} [Fintype I] [DecidableEq I]
    (r : ℝ) (parent a b : I → Bool) (h : ¬(childOf parent a ∧ childOf parent b)) :
    (∏ i, localMass r (parent i) (a i) (b i)) = 0 := by
  have hsome : (∃ i, a i = true ∧ parent i = false) ∨
      (∃ i, b i = true ∧ parent i = false) := by
    by_contra! hn
    apply h
    constructor
    · intro i ha
      cases hi : parent i
      · exact (hn.1 i ha hi).elim
      · rfl
    · intro i hb
      cases hi : parent i
      · exact (hn.2 i hb hi).elim
      · rfl
  rcases hsome with ⟨i,ha,hi⟩ | ⟨i,hb,hi⟩
  · exact tensor_child_support r parent a b i hi (Or.inl ha)
  · exact tensor_child_support r parent a b i hi (Or.inr hb)

private theorem tensor_parent_mass {I : Type*} [Fintype I] [DecidableEq I]
    (r : ℝ) (parent : I → Bool) :
    (∑ a : I → Bool, ∑ b : I → Bool, ∏ i, localMass r (parent i) (a i) (b i)) =
      bernoulliWordMass r parent := by
  simp_rw [tensor_conditional_factor,mul_left_comm (bernoulliWordMass r parent),
    ← Finset.mul_sum,tensor_child_row_total,mul_one]
  rw [← Finset.sum_mul,tensor_child_row_total,one_mul]

/-- On a positive mass of parent masks, suppose every eligible child has a
good list and every pair of children has a compatible pair of candidates.
There is a single deterministic choice on all child masks which agrees on
noisy pairs of mass at least the parent mass divided by the square of list size. -/
theorem exists_fairChildListSelection (n N : ℕ) (hN : 0 < N)
    (r ε : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (GoodParent GoodChild : (Fin n → Bool) → Prop)
    (Compatible : (Fin n → Bool) → (Fin n → Bool) → Fin N → Fin N → Prop)
    (hParent : ε ≤ ∑ p : Fin n → Bool, if GoodParent p then bernoulliWordMass r p else 0)
    (hChild : ∀ p a, GoodParent p → childOf p a → GoodChild a)
    (hdiag : ∀ a, GoodChild a → ∀ j, Compatible a a j j)
    (hPair : ∀ p a b, GoodParent p → childOf p a → childOf p b → ∃ i j, Compatible a b i j) :
    ∃ pick : (Fin n → Bool) → Fin N,
      ε/(N:ℝ)^2 ≤ finitePairEventMass (biasedWordPairMass (childBias r) (childNoise r))
        (fun q => GoodChild q.1 ∧ GoodChild q.2 ∧ Compatible q.1 q.2 (pick q.1) (pick q.2)) := by
  let X := Fin n → Bool
  let Z := X × X × X
  let w (z : Z) := ∏ i, localMass r (z.1 i) (z.2.1 i) (z.2.2 i)
  let A (z : Z) := GoodParent z.1 ∧ childOf z.1 z.2.1 ∧ childOf z.1 z.2.2
  let C (z : Z) := Compatible z.2.1 z.2.2
  have hw (z : Z) : 0 ≤ w z :=
    Finset.prod_nonneg fun i _ => localMass_nonneg r hr.le hr1.le (z.1 i) (z.2.1 i) (z.2.2 i)
  have hA : (∑ z : Z, if A z then w z else 0) =
      ∑ p : X, if GoodParent p then bernoulliWordMass r p else 0 := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro p _
    rw [Fintype.sum_prod_type]
    by_cases hp : GoodParent p
    · rw [ite_eq_left hp,← tensor_parent_mass]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      by_cases h : childOf p a ∧ childOf p b
      · exact ite_eq_left (show A (p,a,b) from ⟨hp,h⟩)
      · rw [ite_eq_right (show ¬A (p,a,b) from fun ha => h ha.2),
          wordMass_zero_of_not_child r p a b h]
    · rw [ite_eq_right hp]
      exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
        ite_eq_right (show ¬A (p,a,b) from fun h => hp h.1)
  obtain ⟨pick,hpick⟩ := FiniteListChoice.exists_choice_average w (fun z => z.2.1) (fun z => z.2.2)
    A N hN C hw
    (fun z hz he j => by
      change Compatible z.2.1 z.2.2 j j
      rw [← he]
      exact hdiag _ (hChild _ _ hz.1 hz.2.1) j)
    (fun z hz => hPair _ _ _ hz.1 hz.2.1 hz.2.2)
  refine ⟨pick,?_⟩
  have hA' : (∑ z : Z, @ite ℝ (A z) (Classical.propDecidable _) (w z) 0) =
      ∑ p : X, if GoodParent p then bernoulliWordMass r p else 0 := by
    rw [← hA]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : A z <;> simp [hz]
  have h0 := (div_le_div_of_nonneg_right (hParent.trans_eq hA'.symm) (sq_nonneg (N:ℝ))).trans hpick
  let F (a b : X) : ℝ := if GoodChild a ∧ GoodChild b ∧ Compatible a b (pick a) (pick b) then 1 else 0
  have hbound : (∑ z : Z, @ite ℝ (A z ∧ C z (pick z.2.1) (pick z.2.2))
        (@instDecidableAnd _ _ (Classical.propDecidable _) (Classical.propDecidable _)) (w z) 0) ≤
      ∑ z : Z, w z * F z.2.1 z.2.2 := by
    apply Finset.sum_le_sum
    intro z _
    by_cases hz : A z ∧ C z (pick z.2.1) (pick z.2.2)
    · have hF : F z.2.1 z.2.2 = 1 :=
        ite_eq_left ⟨hChild _ _ hz.1.1 hz.1.2.1,hChild _ _ hz.1.1 hz.1.2.2,hz.2⟩
      rw [ite_eq_left hz,hF,mul_one]
    · rw [ite_eq_right hz]
      exact mul_nonneg (hw z) (by unfold F; split <;> norm_num)
  have H := tensor_expectation r hr hr1 F
  apply h0.trans (hbound.trans_eq ?_)
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  change (∑ p : X, ∑ a : X, ∑ b : X, (∏ i, localMass r (p i) (a i) (b i))*F a b) = _
  rw [H,finitePairEventMass,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases hab : GoodChild a ∧ GoodChild b ∧ Compatible a b (pick a) (pick b) <;>
    simp [F,hab,biasedWordPairMass,tensorWordNoise]

end FairChildMaskLaw
end Green17
