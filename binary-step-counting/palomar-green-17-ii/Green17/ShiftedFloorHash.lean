module
public import Green17.FloorGridCluster
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-! Two shifted scalar floor hashes. They can be used after a standard
Gaussian projection to reduce noisy small-ball estimates to bucket collisions. -/
public section
namespace Green17
namespace ShiftedFloorHash

private theorem near_floor_pair_of_le (a b : ℝ) (hab : a ≤ b) (hnear : b - a ≤ 1/4) :
    ⌊a⌋ = ⌊b⌋ ∨ ⌊a + 1/2⌋ = ⌊b + 1/2⌋ := by
  let k : ℤ := ⌊a⌋
  have ha₀ : (k : ℝ) ≤ a := Int.floor_le a
  have ha₁ : a < (k : ℝ) + 1 := Int.lt_floor_add_one a
  by_cases hb : b < (k : ℝ) + 1
  · left
    exact (Int.floor_eq_iff.mpr ⟨ha₀.trans hab, hb⟩ : ⌊b⌋ = k).symm
  · right
    have hb₀ : (k : ℝ) + 1 ≤ b := le_of_not_gt hb
    have hleft : ⌊a + 1/2⌋ = k + 1 := by
      apply Int.floor_eq_iff.mpr
      push_cast
      constructor <;> linarith
    have hright : ⌊b + 1/2⌋ = k + 1 := by
      apply Int.floor_eq_iff.mpr
      push_cast
      constructor <;> linarith
    rw [hleft, hright]

/-- Close points collide in at least one of the unshifted and half-shifted grids. -/
theorem near_floor_pair (a b : ℝ) (h : |a - b| ≤ 1/4) :
    ⌊a⌋ = ⌊b⌋ ∨ ⌊a + 1/2⌋ = ⌊b + 1/2⌋ := by
  obtain ⟨hlo,hhi⟩ := abs_le.mp h
  rcases le_total a b with hab | hba
  · exact near_floor_pair_of_le a b hab (by linarith)
  · exact (near_floor_pair_of_le b a hba hhi).imp Eq.symm Eq.symm

/-- Any same-bin collision forces distance less than one bin width. -/
theorem dist_lt_of_floor_eq (a b t : ℝ) (h : ⌊a + t⌋ = ⌊b + t⌋) :
    |a - b| < 1 := by
  have ha₀ := Int.floor_le (a + t)
  have ha₁ := Int.lt_floor_add_one (a + t)
  have hb₀ := Int.floor_le (b + t)
  have hb₁ := Int.lt_floor_add_one (b + t)
  rw [h] at ha₀ ha₁
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

@[expose] noncomputable def hash (width : ℝ) (shift : Bool) (a : ℝ) : ℤ :=
  ⌊a / width + if shift then 1/2 else 0⌋

theorem exists_hash_eq_of_dist_le (W a b : ℝ) (hW : 0 < W)
    (h : |a - b| ≤ W / 4) : ∃ s, hash W s a = hash W s b := by
  have hab : |a / W - b / W| ≤ 1/4 := by
    rw [← sub_div, abs_div, abs_of_pos hW, div_le_iff₀ hW]
    linarith
  exact (near_floor_pair _ _ hab).elim
    (fun hh => ⟨false, by simpa [hash] using hh⟩)
    (fun hh => ⟨true, by simpa [hash] using hh⟩)

theorem dist_lt_of_hash_eq (W a b : ℝ) (hW : 0 < W) (s : Bool)
    (h : hash W s a = hash W s b) : |a - b| < W := by
  have hh := dist_lt_of_floor_eq (a / W) (b / W) (if s then 1/2 else 0) h
  rw [← sub_div, abs_div, abs_of_pos hW, div_lt_iff₀ hW, one_mul] at hh
  exact hh

#print axioms exists_hash_eq_of_dist_le
#print axioms dist_lt_of_hash_eq

end ShiftedFloorHash
end Green17
