module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

public section
open scoped BigOperators
namespace Green17.PhaseHaar

/-- The orientation is for a score in the second role shifted forward by one. -/
@[expose] noncomputable def rotationMatrix (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun a b => if a = b then 1/2 else if a = 0 then s else -s

theorem rotationMatrix_cube (s : ℝ) (hs : s^2 = 3/4) :
    rotationMatrix s ^ 3 = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [pow_succ,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_two,rotationMatrix] <;>
    nlinarith [congrArg (fun z : ℝ => z * s) hs]

theorem rotationMatrix_six (s : ℝ) (hs : s^2 = 3/4) :
    rotationMatrix s ^ 6 = 1 := by
  rw [show (6:ℕ) = 3*2 from rfl, pow_mul, rotationMatrix_cube _ hs]
  simp

theorem rotationMatrix_transpose_mul_self (s : ℝ) (hs : s^2 = 3/4) :
    (rotationMatrix s).transpose * rotationMatrix s = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_two,rotationMatrix] <;> nlinarith

theorem rotationMatrix_transpose_eq_pow (s : ℝ) (hs : s^2 = 3/4) :
    (rotationMatrix s).transpose = rotationMatrix s ^ 5 := by
  calc
    _ = (rotationMatrix s).transpose * rotationMatrix s ^ 6 := by rw [rotationMatrix_six _ hs,mul_one]
    _ = _ := by rw [show (6:ℕ) = 5 + 1 by decide,pow_succ',← mul_assoc,
      rotationMatrix_transpose_mul_self _ hs,one_mul]

@[expose] noncomputable def centeredScore2 (a b : ℝ) (k : Fin 2) (x : Fin 3) : ℝ :=
  if k = 0 then if x = 0 then a else if x = 1 then -a else 0
  else if x = 2 then -2*b else b

set_option maxHeartbeats 1000000 in
/-- Exact cross-Gram for the flat diagonal-plus-step law. The cyclic
orientation is kept explicit for subsequent tensor powers. -/

theorem centeredScore2_role_gram (a b : ℝ) (ha : a^2 = 3/2) (hb : b^2 = 1/2)
    (j l : Fin 3) (k m : Fin 2) :
    (∑ x : Fin 3, (1/6 : ℝ) *
      (centeredScore2 a b k x * centeredScore2 a b m x +
        centeredScore2 a b k (x+j) * centeredScore2 a b m (x+l))) =
      (if j = l then (1 : Matrix (Fin 2) (Fin 2) ℝ) else
        (1/2 : ℝ) • (if l = j+1 then rotationMatrix (a*b) else (rotationMatrix (a*b)).transpose)) k m := by
  fin_cases j <;> fin_cases l <;> fin_cases k <;> fin_cases m <;>
    norm_num [Fin.sum_univ_three,centeredScore2,rotationMatrix,Matrix.one_apply,
      Matrix.transpose_apply,Matrix.smul_apply,smul_eq_mul] <;> nlinarith

#print axioms centeredScore2_role_gram
#print axioms rotationMatrix_transpose_eq_pow
end Green17.PhaseHaar
