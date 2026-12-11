module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Graffiti356
open Finset
open scoped BigOperators

def tent (d i : ℕ) := min (i + 1) (d - (i + 1))
def tentSum (d : ℕ) := ∑ i ∈ range (d-1), tent d i

lemma tentSum_step {d : ℕ} (hd : 2 ≤ d) : tentSum (d+2) = tentSum d + (d+1) := by
  have hr : d + 2 - 1 = (d - 1 + 1) + 1 := by omega
  unfold tentSum
  rw [hr, sum_range_succ, sum_range_succ']
  have hs : ∑ i ∈ range (d-1), tent (d+2) (i+1) =
      (∑ i ∈ range (d-1), tent d i) + (d-1) := by
    have e : (∑ _i ∈ range (d-1), (1 : ℕ)) = d-1 := by simp
    calc
      _ = ∑ i ∈ range (d-1), (tent d i + 1) := by
        apply sum_congr rfl
        intro i hi
        have h : i < d-1 := mem_range.mp hi
        unfold tent
        omega
      _ = _ := by rw [sum_add_distrib, e]
  rw [hs]
  unfold tent
  omega

lemma tentSum_bound (d : ℕ) (hd : 2 ≤ d) :
    2 * tentSum d ≤ ((d+2)/2) * (d-1) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h : d ≤ 3
    · have hh : d = 2 ∨ d = 3 := by omega
      rcases hh with rfl | rfl <;> decide
    · have hd' : 2 ≤ d-2 := by omega
      have hd'' : d-2 < d := by omega
      have e : d-2+2 = d := by omega
      rw [← e, tentSum_step hd']
      have ih' := ih (d-2) hd'' hd'
      set n := d-2
      have hw : (n+2+2)/2 = (n+2)/2 + 1 := by omega
      have hx : n+2-1 = (n-1)+2 := by omega
      rw [hw, hx]
      have hq : n+1 ≤ 2*((n+2)/2) := by omega
      have hxx : (n - 1) + 2 = n+1 := by omega
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
      omega

lemma triangular (m : ℕ) : 2 * (∑ i ∈ range m, (i+1)) = m * (m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, Nat.mul_add, ih]
    ring

lemma bound_by_partition {V : Type*} [DecidableEq V] (U trunk : Finset V)
    (d : ℕ) (hd : 2 ≤ d) (htr : trunk ⊆ U) (f : V → ℕ)
    (hcard : trunk.card = d-1) (hsum : (∑ x ∈ trunk, f x) ≤ tentSum d)
    (F : V → V)
    (hfibre : ∀ j : V, let W := (U \ trunk).filter (fun v => F v = j)
      2 * (∑ v ∈ W, f v) ≤ ((d+2)/2) * W.card) :
    2 * (∑ x ∈ U, f x) ≤ ((d+2)/2) * U.card := by
  classical
  let O := U \ trunk
  let I := O.image F
  have sumO : (∑ v ∈ O, f v) =
      ∑ j ∈ I, ∑ v ∈ O.filter (fun v => F v = j), f v :=
    (sum_fiberwise_of_maps_to (g := F) (s := O) (t := I)
      (fun v h => mem_image_of_mem _ h) f).symm
  have cardO : O.card = ∑ j ∈ I, (O.filter (fun v => F v = j)).card := by
    simpa only [card_eq_sum_ones] using
      (sum_fiberwise_of_maps_to (g := F) (s := O) (t := I)
        (fun v h => mem_image_of_mem _ h) (fun _ => (1 : ℕ))).symm
  have hO : 2 * (∑ v ∈ O, f v) ≤ ((d+2)/2) * O.card := by
    rw [sumO, cardO, mul_sum, mul_sum]
    exact sum_le_sum fun j _ => hfibre j
  have hI : 2 * (∑ v ∈ trunk, f v) ≤ ((d+2)/2) * trunk.card := by
    rw [hcard]
    exact (Nat.mul_le_mul_left _ hsum).trans (tentSum_bound d hd)
  have ec : O.card + trunk.card = U.card := card_sdiff_add_card_eq_card htr
  rw [← sum_sdiff htr, Nat.mul_add, ← ec, Nat.mul_add]
  exact Nat.add_le_add hO hI

end Graffiti356
