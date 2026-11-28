module
public import Green17.FiniteClusterCover

/-! Averaging independent near pairs produces a center of positive ball mass,
and preserves the predicate imposed on both endpoints. -/
public section
open scoped BigOperators
namespace Green17
open Classical

theorem exists_center_of_independent_close {X : Type*} [Fintype X]
    (μ : X → ℝ) (G : X → Prop) (close : X → X → Prop) (δ : ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x ≤ 1) (hδ : 0 < δ)
    (hclose : δ ≤ finitePairEventMass (fun q : X × X => μ q.1 * μ q.2)
      (fun q => G q.1 ∧ G q.2 ∧ close q.1 q.2)) :
    ∃ a, G a ∧ δ ≤ ∑ b, if G b ∧ close a b then μ b else 0 := by
  let m (a : X) : ℝ := ∑ b, if G b ∧ close a b then μ b else 0
  have hmass : finitePairEventMass (fun q : X × X => μ q.1 * μ q.2)
      (fun q => G q.1 ∧ G q.2 ∧ close q.1 q.2) =
      ∑ a, μ a * (if G a then m a else 0) := by
    unfold finitePairEventMass
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    by_cases hg : G a
    · simp only [hg, true_and, ite_true, m, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      by_cases hh : G b ∧ close a b <;> simp [hh]
    · simp [hg]
  by_contra! h
  let k (a : X) : ℝ := if G a then m a else 0
  have hk (a : X) : k a < δ := by
    by_cases ha : G a
    · simpa only [k,ha,ite_true] using h a ha
    · simpa only [k,ha,ite_false] using hδ
  have hpos : ∃ a, 0 < μ a := by
    by_contra! hn
    have hzero : ∀ a, μ a = 0 := fun a => le_antisymm (hn a) (hμ a)
    have hm0 : (∑ a, μ a * (if G a then m a else 0)) = 0 := by simp [hzero]
    exact hδ.not_ge (hclose.trans_eq (hmass.trans hm0))
  obtain ⟨a, ha⟩ := hpos
  have hh : (∑ x, μ x * k x) < ∑ x, μ x * δ := by
    apply Finset.sum_lt_sum
    · exact fun b _ => mul_le_mul_of_nonneg_left (hk b).le (hμ b)
    · exact ⟨a, Finset.mem_univ _, mul_lt_mul_of_pos_left (hk a) ha⟩
  have hh' : (∑ x, μ x * δ) ≤ δ := by
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left hδ.le hμ1
  exact (not_lt_of_ge (hmass ▸ hclose)) (hh.trans_le hh')

#print axioms exists_center_of_independent_close
end Green17
