module

public import Green17.TernaryScores
public import Green17.Finite
import all Green17.Finite

/-! Exact comparison of the concrete product-atom law with the challenge count. -/

public section

open scoped BigOperators
open Classical

namespace Green17

/-- Product atoms are literally independent choices of base point and Boolean step. -/
def ternaryAtomWordEquiv (n : ℕ) :
    (Fin n → TernaryAtom) ≃ F3 n × (Fin n → Bool) where
  toFun x := (fun i => (x i).1, fun i => (x i).2)
  invFun p i := (p.1 i, p.2 i)
  left_inv _ := funext fun _ => Prod.eta _
  right_inv p := Prod.eta p

theorem ternaryRole_zero_eq {n : ℕ} (x : Fin n → TernaryAtom) :
    (fun i => (ternaryRole 0 (x i) : ZMod 3)) = (ternaryAtomWordEquiv n x).1 := by
  funext i
  change (x i).1 + (if (x i).2 then (0 : Fin 3) else 0) = (x i).1
  simp

theorem ternaryRole_one_eq {n : ℕ} (x : Fin n → TernaryAtom) :
    (fun i => (ternaryRole 1 (x i) : ZMod 3)) =
      (ternaryAtomWordEquiv n x).1 + binaryStep n (ternaryAtomWordEquiv n x).2 := by
  funext i
  change (x i).1 + (if (x i).2 then (1 : Fin 3) else 0) =
    (x i).1 + (if (x i).2 then (1 : Fin 3) else 0)
  rfl

theorem ternaryRole_two_eq {n : ℕ} (x : Fin n → TernaryAtom) :
    (fun i => (ternaryRole 2 (x i) : ZMod 3)) =
      (ternaryAtomWordEquiv n x).1 + 2 • binaryStep n (ternaryAtomWordEquiv n x).2 := by
  funext i
  change (x i).1 + (if (x i).2 then (2 : Fin 3) else 0) =
    (x i).1 + 2 • (if (x i).2 then (1 : Fin 3) else 0)
  cases h : (x i).2 <;> norm_num [h, two_nsmul]

/-- All three progression points lie in the set. -/
def ternaryAtomGood {n : ℕ} (A : Finset (F3 n)) (x : Fin n → TernaryAtom) : Prop :=
  (fun i => (ternaryRole 0 (x i) : ZMod 3)) ∈ A ∧
  (fun i => (ternaryRole 1 (x i) : ZMod 3)) ∈ A ∧
  (fun i => (ternaryRole 2 (x i) : ZMod 3)) ∈ A

theorem card_ternaryAtomGood {n : ℕ} (A : Finset (F3 n)) :
    Nat.card {x : Fin n → TernaryAtom // ternaryAtomGood A x} =
      numRestrictedAPsWithDiagonal A := by
  rw [numRestrictedAPsWithDiagonal_eq_card_binary]
  refine Nat.card_congr (Equiv.subtypeEquiv (ternaryAtomWordEquiv n) ?_)
  intro x
  simp only [ternaryAtomGood, ternaryRole_zero_eq, ternaryRole_one_eq, ternaryRole_two_eq]
  rfl

/-- The finite weighted count on true progression atoms is the normalized
challenge count including diagonal steps. -/

theorem sum_ternaryAtomGood_probability {n : ℕ} (A : Finset (F3 n)) :
    (∑ x : Fin n → TernaryAtom, if ternaryAtomGood A x then
      coordinateProductWeight (fun _ => ternaryWeight) x else 0) =
        (numRestrictedAPsWithDiagonal A : ℝ) / 6 ^ n := by
  classical
  have hw (x : Fin n → TernaryAtom) :
      coordinateProductWeight (fun _ => ternaryWeight) x = (1 / 6 : ℝ) ^ n := by
    simp [coordinateProductWeight, ternaryWeight]
  simp only [hw]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [← Fintype.card_subtype (ternaryAtomGood A), ← Nat.card_eq_fintype_card,
    card_ternaryAtomGood]
  simp [inv_pow, div_eq_mul_inv]

end Green17
