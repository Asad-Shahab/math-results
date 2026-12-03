import Lean
namespace F614040
def reach (nbr : Nat → List Nat) : Nat → Nat → Nat → Nat
  | 0, _, u => 1 <<< u
  | k+1, p, u => ((nbr u).map (fun v => if v = p then 0 else reach nbr k u v)).foldr (· ||| ·) (1 <<< u)

inductive Side (nbr : Nat → List Nat) : Nat → Nat → Nat → Nat → Prop
  | here (d p u) : Side nbr d p u u
  | step {d p u v w} : v ∈ nbr u → v ≠ p → Side nbr d u v w → Side nbr (d+1) p u w

private theorem foldBits (bs : List Nat) (b a r : Nat) (h : a ∈ bs) (ht : a.testBit r = true) :
    (bs.foldr (· ||| ·) b).testBit r = true := by
  induction bs with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true,List.mem_cons] at *
    rcases h with rfl | h
    · exact Or.inl ht
    · exact Or.inr (ih h)

private theorem foldBase (bs : List Nat) (b r : Nat) (ht : b.testBit r = true) :
    (bs.foldr (· ||| ·) b).testBit r = true := by
  induction bs with
  | nil => exact ht
  | cons x xs ih => rw [List.foldr_cons,Nat.testBit_or,ih]; simp

private theorem bitAt (u : Nat) : (1 <<< u : Nat).testBit u = true := by
  rw [Nat.testBit_shiftLeft]
  simp [Nat.testBit_zero]

theorem reach_sound {nbr d p u w} (h : Side nbr d p u w) : (reach nbr d p u).testBit w = true := by
  induction h with
  | here d p u =>
    cases d with
    | zero => exact bitAt u
    | succ d => exact foldBase _ _ _ (bitAt u)
  | @step d p u v w hv hne h ih =>
    unfold reach
    apply foldBits _ _ (reach nbr d u v) _
    · apply List.mem_map.mpr
      exact ⟨v,hv,if_neg hne⟩
    · exact ih

theorem disjointSide {nbr : Nat → List Nat} {d u v w : Nat}
  (H : reach nbr d u v &&& reach nbr d v u = 0) (hv : Side nbr d u v w) (hu : Side nbr d v u w) : False := by
  have hb := congrArg (fun x : Nat => x.testBit w) H
  simp [Nat.testBit_and, reach_sound hv, reach_sound hu] at hb
end F614040
