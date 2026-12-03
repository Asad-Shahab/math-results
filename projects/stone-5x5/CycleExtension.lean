import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
open scoped BigOperators
namespace StoneCycle

/-- The four-cycle complementarity problem with one extra coordinate. -/
def W (c z : Fin 4 → ℝ) (s : ℝ) (q : Fin 4 → ℝ) (i : Fin 4) :=
  z (i+1) + c i * s + q i

def T (d z : Fin 4 → ℝ) (a s t : ℝ) :=
  (∑ i, d i * z i) + a * s + t

def Feasible (c d : Fin 4 → ℝ) (a : ℝ) (q : Fin 4 → ℝ) (t : ℝ) : Prop :=
  ∃ z s, (∀ i, 0 ≤ z i) ∧ 0 ≤ s ∧ (∀ i, 0 ≤ W c z s q i) ∧ 0 ≤ T d z a s t

def Solvable (c d : Fin 4 → ℝ) (a : ℝ) (q : Fin 4 → ℝ) (t : ℝ) : Prop :=
  ∃ z s, (∀ i, 0 ≤ z i) ∧ 0 ≤ s ∧ (∀ i, 0 ≤ W c z s q i) ∧ 0 ≤ T d z a s t ∧
    (∀ i, z i * W c z s q i = 0) ∧ s * T d z a s t = 0

noncomputable def badQ (i : Fin 4) (k : Fin 4) : ℝ := if k = i then -1 else 1

lemma next_ne (i : Fin 4) : i + 1 ≠ i := by
  fin_cases i <;> decide

lemma feasible_bad (c d : Fin 4 → ℝ) (a : ℝ) (i : Fin 4) :
    Feasible c d a (badQ i) (|d (i+1)| + 1) := by
  classical
  let z : Fin 4 → ℝ := fun j => if j = i+1 then 1 else 0
  refine ⟨z, 0, ?_, le_rfl, ?_, ?_⟩
  · intro j
    dsimp [z]
    split <;> norm_num
  · intro j
    by_cases hj : j = i
    · subst j
      simp [W, badQ, z]
    · simp only [W, mul_zero, add_zero, badQ, hj, ite_false, z]
      split <;> norm_num
  · have hs : (∑ j, d j * z j) = d (i+1) := by
      rw [Finset.sum_eq_single (i+1)]
      · simp [z]
      · intro j _ hj; simp [z, hj]
      · simp
    unfold T
    rw [hs]
    simp only [mul_zero, add_zero]
    linarith [neg_abs_le (d (i+1))]

lemma not_solvable_bad (c d : Fin 4 → ℝ) (a : ℝ) (i : Fin 4)
    (h : (c i ≤ 0 ∧ 0 ≤ c (i+1)) ∨ ((∀ j, 0 ≤ d j) ∧ 0 ≤ a)) :
    ¬ Solvable c d a (badQ i) (|d (i+1)| + 1) := by
  rintro ⟨z, s, hz, hs, hw, _, hcomp, hlast⟩
  have hn := next_ne i
  have hshape : (c i * s ≤ 0) ∧ 0 ≤ c (i+1) * s := by
    rcases h with h | ⟨hd, ha⟩
    · exact ⟨mul_nonpos_of_nonpos_of_nonneg h.1 hs, mul_nonneg h.2 hs⟩
    · have hpos : 0 < T d z a s (|d (i+1)| + 1) := by
        unfold T
        have hsum : 0 ≤ ∑ j, d j * z j := Finset.sum_nonneg (fun j _ => mul_nonneg (hd j) (hz j))
        linarith [mul_nonneg ha hs, abs_nonneg (d (i+1))]
      have hsz : s = 0 := (mul_eq_zero.mp hlast).resolve_right hpos.ne'
      simp [hsz]
  have hp := hw i
  simp [W, badQ] at hp
  have hzp : 0 < z (i+1) := by linarith [hshape.1]
  have hwp : 0 < W c z s (badQ i) (i+1) := by
    simp only [W, badQ, ite_eq_right hn]
    linarith [hz ((i+1)+1), hshape.2]
  exact (mul_pos hzp hwp).ne' (hcomp (i+1))

lemma transition_or_uniform (c : Fin 4 → ℝ) :
    (∃ i, c i ≤ 0 ∧ 0 ≤ c (i+1)) ∨ (∀ i, 0 < c i) ∨ (∀ i, c i < 0) := by
  by_contra hh
  push Not at hh
  have step (i : Fin 4) : c i ≤ 0 → c (i+1) < 0 := hh.1 i
  obtain ⟨i, hi⟩ := hh.2.1
  obtain ⟨j, hj⟩ := hh.2.2
  have h1 := step i hi
  have h2 := step (i+1) h1.le
  have h3 := step ((i+1)+1) h2.le
  have h4 := step (((i+1)+1)+1) h3.le
  fin_cases i <;> fin_cases j <;> first
    | exact (not_lt_of_ge hj) h1
    | exact (not_lt_of_ge hj) h2
    | exact (not_lt_of_ge hj) h3
    | exact (not_lt_of_ge hj) h4

/--
A unit weighted directed four-cycle cannot extend by one coordinate to a
Q₀ block if the three-cycle products in the original and swapped frame
are nonnegative. The latter sign constraints are necessary for a fully
semimonotone Q₀ matrix by Ghosh's order-3 exclusion.
-/
theorem one_extension_not_Q0 (c d : Fin 4 → ℝ) (a : ℝ)
    (ha : 0 ≤ a)
    (htriple : ∀ i, 0 ≤ c (i+1) * d i)
    (hswap : ∀ i, 0 ≤ (-c (i+1)) * d i) :
    ∃ q t, Feasible c d a q t ∧ ¬ Solvable c d a q t := by
  have ex : ∃ i : Fin 4, (c i ≤ 0 ∧ 0 ≤ c (i+1)) ∨ ((∀ j, 0 ≤ d j) ∧ 0 ≤ a) := by
    rcases transition_or_uniform c with ⟨i, hi⟩ | hp | hn
    · exact ⟨i, Or.inl hi⟩
    · exact ⟨0, Or.inr ⟨fun j => nonneg_of_mul_nonneg_right (htriple j) (hp (j+1)), ha⟩⟩
    · exact ⟨0, Or.inr ⟨fun j => nonneg_of_mul_nonneg_right (hswap j) (neg_pos.mpr (hn (j+1))), ha⟩⟩
  obtain ⟨i, hi⟩ := ex
  exact ⟨badQ i, |d (i+1)| + 1, feasible_bad c d a i, not_solvable_bad c d a i hi⟩

/-- The principal triple on `i,i+1,outside` in the original frame. -/
def originalTriple (c d : Fin 4 → ℝ) (a : ℝ) (i : Fin 4) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, c i; 0, 0, c (i+1); d i, d (i+1), a]

/-- The complementary principal triple in the full four-cycle pivot frame,
listed in the reverse cycle order. The trailing diagonal is unrestricted here. -/
def pivotTriple (c d : Fin 4 → ℝ) (a' : ℝ) (i : Fin 4) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, -c (i-2); 0, 0, -c (i+1); d i, d (i-1), a']

theorem det_originalTriple (c d : Fin 4 → ℝ) (a : ℝ) (i : Fin 4) :
    (originalTriple c d a i).det = c (i+1) * d i := by
  simp [Matrix.det_fin_three, originalTriple]

theorem det_pivotTriple (c d : Fin 4 → ℝ) (a' : ℝ) (i : Fin 4) :
    (pivotTriple c d a' i).det = (-c (i+1)) * d i := by
  simp [Matrix.det_fin_three, pivotTriple]

/-- All unit positive four-cycle extensions meeting the necessary minor
inequalities in the two frames fail the Q₀ conclusion. -/
theorem not_Q0_of_minor_signs (c d : Fin 4 → ℝ) (a a' : ℝ)
    (ha : 0 ≤ a)
    (ho : ∀ i, 0 ≤ (originalTriple c d a i).det)
    (hp : ∀ i, 0 ≤ (pivotTriple c d a' i).det) :
    ∃ q t, Feasible c d a q t ∧ ¬ Solvable c d a q t := by
  exact one_extension_not_Q0 c d a ha
    (fun i => det_originalTriple c d a i ▸ ho i)
    (fun i => det_pivotTriple c d a' i ▸ hp i)

#print axioms not_Q0_of_minor_signs
#print axioms one_extension_not_Q0
end StoneCycle
