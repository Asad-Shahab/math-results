import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Push

open scoped BigOperators
namespace StoneFive

abbrev Four := Fin 4

def pairMinor (M : Matrix Four Four ℝ) (i j : Four) : ℝ :=
  ( !![M i i, M i j; M j i, M j j] : Matrix (Fin 2) (Fin 2) ℝ).det

def tripleMinor (M : Matrix Four Four ℝ) (i j k : Four) : ℝ :=
  ( !![M i i,M i j,M i k; M j i,M j j,M j k; M k i,M k j,M k k]
    : Matrix (Fin 3) (Fin 3) ℝ).det

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- A four-point permutation without cycles of lengths one or two is a four-cycle. -/
private theorem cycle_cases :
    ∀ p : Equiv.Perm Four, (∀ i, p i ≠ i ∧ p (p i) ≠ i) →
      (∀ i, p (p (p (p i))) = i) ∧
      ∀ i j, j = i ∨ j = p i ∨ p j = i ∨ p (p j) = i := by decide

/-- A nonsingular real order-four matrix with all nonempty proper principal minors zero
has exactly the four edges of one directed cycle. Allowing repeated indices in the
minor hypotheses adds only determinants with repeated rows. -/
theorem core_is_cycle (M : Matrix Four Four ℝ) (hd : M.det ≠ 0)
    (h1 : ∀ i, M i i = 0) (h2 : ∀ i j, pairMinor M i j = 0)
    (h3 : ∀ i j k, tripleMinor M i j k = 0) :
    ∃ p : Equiv.Perm Four, (∀ i, p i ≠ i ∧ p (p i) ≠ i ∧ p (p (p (p i))) = i) ∧
      ∀ i j, M j i ≠ 0 ↔ j = p i := by
  classical
  have pair (i j : Four) (h : M j i ≠ 0) : M i j = 0 := by
    have H := h2 i j
    simpa [pairMinor,Matrix.det_fin_two,h1,h] using H
  have triangle (i j k : Four) (hji : M j i ≠ 0) (hkj : M k j ≠ 0) :
      M i k = 0 := by
    have H := h3 i j k
    simpa [tripleMinor, Matrix.det_fin_three,h1,pair i j hji,pair j k hkj,hji,hkj] using H
  have ex : ∃ p : Equiv.Perm Four, ∀ i, M (p i) i ≠ 0 := by
    by_contra! hn
    apply hd
    rw [Matrix.det_apply']
    apply Finset.sum_eq_zero
    intro p _
    obtain ⟨i,hi⟩ := hn p
    have hz : ∏ j, M (p j) j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
    simp [hz]
  obtain ⟨p,hp⟩ := ex
  have short (i : Four) : p i ≠ i ∧ p (p i) ≠ i := by
    constructor
    · intro h
      exact hp i (by rw [h,h1])
    · intro h
      have hn := hp (p i)
      rw [h] at hn
      exact hn (pair i (p i) (hp i))
  obtain ⟨hfour,splitcases⟩ := cycle_cases p short
  refine ⟨p,(fun i => ⟨(short i).1,(short i).2,hfour i⟩),?_⟩
  intro i j
  constructor
  · intro h
    rcases splitcases i j with eq|eq|eq|eq
    · exact (h (by rw [eq,h1])).elim
    · exact eq
    · exact (h (pair j i (by simpa only [eq] using hp j))).elim
    · exact (h (triangle j (p j) i (hp j) (by simpa only [eq] using hp (p j)))).elim
  · rintro rfl
    exact hp i

#print axioms core_is_cycle
end StoneFive
