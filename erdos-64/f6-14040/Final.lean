import FinWitness
import Degree
import BaseGirth

namespace F614040
open EG64

theorem adjacency14040_cubic (a : Fin 14040) :
    ∃ x y z : Fin 14040, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      ∀ b, adjacency14040 a b ↔ b = x ∨ b = y ∨ b = z :=
  adjacency14040_cubic_of preciselyThree a

theorem adjacency14040_noBadLength {n} (hn : BadLength n) :
    ¬ Nonempty (ClosedSeq (Fin 14040) adjacency14040 n) :=
  adjacency14040_cycles (fun {_} => baseGirth) hn

theorem adjacency14040_noPowerCycle (k : Nat) (lo : 2 ≤ k) (hi : k ≤ 6) :
    ¬ Nonempty (ClosedSeq (Fin 14040) adjacency14040 (2^k)) := by
  apply adjacency14040_noBadLength
  have bounds : k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
  rcases bounds with rfl | rfl | rfl | rfl | rfl <;> unfold BadLength <;> decide

/-- A concrete cubic simple graph on exactly 14,040 vertices has no
cycle of length 4, 8, 16, 32, or 64. -/
theorem exists_cubic_14040_noPowersThrough64 :
    ∃ r : Fin 14040 → Fin 14040 → Prop,
      (∀ a b, r a b → r b a) ∧
      (∀ a, ¬r a a) ∧
      (∀ a, ∃ x y z, x≠y ∧ x≠z ∧ y≠z ∧ ∀ b, r a b ↔ b=x ∨ b=y ∨ b=z) ∧
      (∀ k, 2≤k → k≤6 → ¬ Nonempty (ClosedSeq (Fin 14040) r (2^k))) := by
  exact ⟨adjacency14040, fun _ _ => adjacency14040_symm, adjacency14040_irrefl,
    adjacency14040_cubic, adjacency14040_noPowerCycle⟩

#print axioms exists_cubic_14040_noPowersThrough64
end F614040
