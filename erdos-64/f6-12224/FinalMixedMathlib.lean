import MixedMathlib
import FinalMixed

namespace F614040.Mixed
open EG64

open scoped Classical in
/-- A cubic Mathlib simple graph on exactly 12,224 vertices has
no cycle of length 4, 8, 16, 32 or 64. -/
theorem exists_cubic_12224_noPowersThrough64_mathlib :
    ∃ G : SimpleGraph (Fin 12224), G.IsRegularOfDegree 3 ∧
      (∀ u (p : G.Walk u u), p.IsCycle → ∀ k, 2 ≤ k → k ≤ 6 → p.length ≠ 2^k) := by
  obtain ⟨r, hsym, hirr, hreg, hpowers⟩ := exists_cubic_12224_noPowersThrough64
  exact exists_cubic_mathlib_of_powers r hsym hirr hreg hpowers

#print axioms exists_cubic_12224_noPowersThrough64_mathlib
end F614040.Mixed
