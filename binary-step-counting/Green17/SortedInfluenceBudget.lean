module
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

public section
open scoped BigOperators
namespace Green17.PhaseHaar

/-- A single permutation, determined from the combined influence budget,
bounds the influence of every coordinate outside a finite leading window. -/
theorem exists_sorted_tailBudget {n : ℕ} (w : Fin n → ℝ) (h0 : ∀ i, 0 ≤ w i) :
    ∃ e : Equiv.Perm (Fin n), Antitone (w ∘ e) ∧
      ∀ m : ℕ, ∀ i : Fin n, m ≤ i.val →
        w (e i) ≤ (∑ j, w j)/(m+1 : ℝ) := by
  classical
  let e := Tuple.sort (fun i => OrderDual.toDual (w i))
  have he : Antitone (w ∘ e) := Tuple.monotone_sort (fun i => OrderDual.toDual (w i))
  refine ⟨e,he,?_⟩
  intro m i hi
  let emb : Fin (m+1) ↪ Fin n := ⟨Fin.castLE (Nat.succ_le_of_lt (hi.trans_lt i.isLt)),Fin.castLE_injective _⟩
  let s := Finset.univ.map emb
  have hs : s.card = m+1 := by simp [s]
  have hp (j : Fin n) (hj : j ∈ s) : w (e i) ≤ w (e j) := by
    obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hj
    exact he (show emb k ≤ i from (Nat.lt_succ_iff.mp k.isLt).trans hi)
  have hsum :=
    (Finset.sum_le_sum fun j hj => hp j hj :
      (∑ _j ∈ s, w (e i)) ≤ ∑ j ∈ s, w (e j)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => h0 (e j)))
  rw [Finset.sum_const,nsmul_eq_mul,hs, Fintype.sum_equiv e (fun j => w (e j)) w (fun _ => rfl)] at hsum
  apply (le_div_iff₀ (by positivity : 0 < (m+1 : ℝ))).2
  simpa only [Nat.cast_add,Nat.cast_one,mul_comm] using hsum

#print axioms exists_sorted_tailBudget
end Green17.PhaseHaar
