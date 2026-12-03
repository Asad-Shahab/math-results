import Lean
namespace F614040
def orbit (f : Nat → Nat) : Nat → Nat → Nat
  | 0,u => u
  | k+1,u => orbit f k (f u)

theorem noShortOrbit {f rank tick : Nat → Nat} {N : Nat}
    (hn : 0 < N) (stop : ∀ u, rank (f u) ≤ rank u)
    (strict : ∀ u, rank u ≠ 0 → rank (f u) < rank u)
    (clock : ∀ u, rank u = 0 → tick (f u) = (tick u + 1) % N)
    (bounded : ∀ u, tick u < N)
    (u k : Nat) (hk : k+1 < N) (returning : orbit f (k+1) u = u) : False := by
  have descend (w d : Nat) : rank (orbit f d w) ≤ rank w := by
    induction d generalizing w with
    | zero => exact Nat.le_refl _
    | succ d ih => exact Nat.le_trans (ih _) (stop _)
  have hz : rank u = 0 := by
    by_cases h : rank u = 0
    · exact h
    · have ht := Nat.lt_of_le_of_lt (descend (f u) k) (strict u h)
      change rank (orbit f (k+1) u) < rank u at ht
      rw [returning] at ht
      omega
  have ticks (w d : Nat) (hw : rank w = 0) :
      tick (orbit f d w) = (tick w + d) % N := by
    induction d generalizing w with
    | zero => simpa [orbit] using (Nat.mod_eq_of_lt (bounded w)).symm
    | succ d ih =>
      have hr := stop w
      have fr : rank (f w) = 0 := by omega
      simp only [orbit, ih (f w) fr, clock w hw]
      rw [Nat.mod_add_mod]
      congr 1
      omega
  have ht := ticks u (k+1) hz
  rw [returning] at ht
  have hu := bounded u
  rcases Nat.lt_or_ge (tick u + (k+1)) N with hsmall | hbig
  · rw [Nat.mod_eq_of_lt hsmall] at ht
    omega
  · have hsmall : tick u + (k+1) - N < N := by omega
    rw [Nat.mod_eq_sub_mod hbig, Nat.mod_eq_of_lt hsmall] at ht
    -- k+1=N would not contradict the clock; enforce strict length < N separately.
    omega
end F614040
