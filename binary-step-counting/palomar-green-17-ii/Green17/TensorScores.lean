module

public import Green17.MixedMoment
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Tactic.FinCases

/-! A finite tensor score expansion with explicit hypotheses for completeness
and pullback orthogonality. -/

public section

open scoped BigOperators

namespace Green17

/-- Tensor coefficient in the dual local score family. -/
@[expose] noncomputable def tensorScoreCoeff {I K A : Type*}
    [Fintype I] [DecidableEq I] [Fintype A]
    (dual : I → K → A → ℂ) (f : (I → A) → ℂ) (k : I → K) : ℂ :=
  ∑ y : I → A, (∏ i, dual i (k i) (y i)) * f y

/-- Product modes evaluated on a full joint atom, through one role projection. -/
@[expose] noncomputable def tensorScoreMode {I K A S : Type*}
    [Fintype I] [DecidableEq I] [Fintype A]
    (score dual : I → K → A → ℂ) (role : I → S → A)
    (f : (I → A) → ℂ) (k : I → K) (x : I → S) : ℂ :=
  tensorScoreCoeff dual f k * ∏ i, score i (k i) (role i (x i))

/-- The active support of a product score is the set of nonconstant factors. -/
@[expose] noncomputable def scoreSupport {I K : Type*} [Fintype I]
    [DecidableEq K] (zero : K) (k : I → K) : Finset I :=
  Finset.univ.filter (fun i => k i ≠ zero)

/-- Finite tensor completeness, proved directly from the primal-dual one-site
Kronecker identity. In particular this is an actual expansion of arbitrary
functions, rather than an assumption that a chosen mode family represents f. -/
theorem sum_tensorScoreMode_eq {I K A S : Type*}
    [Fintype I] [DecidableEq I] [Fintype K] [Fintype A] [DecidableEq A]
    (score dual : I → K → A → ℂ) (role : I → S → A)
    (f : (I → A) → ℂ)
    (hdual : ∀ i a b, ∑ k, score i k a * dual i k b = if a = b then 1 else 0)
    (x : I → S) :
    ∑ k : I → K, tensorScoreMode score dual role f k x = f (fun i => role i (x i)) := by
  classical
  let r (i : I) := role i (x i)
  unfold tensorScoreMode tensorScoreCoeff
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hpoint (y : I → A) (k : I → K) :
      ((∏ i, dual i (k i) (y i)) * f y) * ∏ i, score i (k i) (role i (x i)) =
        f y * ∏ i, score i (k i) (r i) * dual i (k i) (y i) := by
    rw [Finset.prod_mul_distrib]
    dsimp [r]
    ring
  have houter (y : I → A) :
      (∑ k : I → K, f y * ∏ i, score i (k i) (r i) * dual i (k i) (y i)) =
        f y * ∏ i, (if r i = y i then 1 else 0) := by
    rw [← Finset.mul_sum]
    have hten := Fintype.prod_sum (fun (i : I) (a : K) =>
      score i a (r i) * dual i a (y i))
    rw [← hten]
    simp only [hdual]
  simp only [hpoint, houter]
  rw [Finset.sum_eq_single r]
  · simp [r]
  · intro y _ hyr
    obtain ⟨i, hi⟩ : ∃ i, r i ≠ y i := by
      by_contra! hc
      exact hyr (funext hc).symm
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
  · simp

/-- Different word labels give orthogonal modes on the joint atom space
if their local scores are orthogonal under that role's projected law. -/
theorem tensorScoreMode_orthogonal {I K A S : Type*}
    [Fintype I] [DecidableEq I] [Fintype A] [Fintype S]
    (score dual : I → K → A → ℂ) (role : I → S → A)
    (w : I → S → ℝ) (f : (I → A) → ℂ)
    (hortho : ∀ i a b, a ≠ b →
      ∑ s, (w i s : ℂ) * (score i a (role i s) * star (score i b (role i s))) = 0)
    (k l : I → K) (hne : k ≠ l) :
    ∑ x : I → S, (coordinateProductWeight w x : ℂ) *
      (tensorScoreMode score dual role f k x *
        star (tensorScoreMode score dual role f l x)) = 0 := by
  classical
  let Kc := tensorScoreCoeff dual f k
  let Lc := tensorScoreCoeff dual f l
  have hpoint (x : I → S) : (coordinateProductWeight w x : ℂ) *
      (tensorScoreMode score dual role f k x *
        star (tensorScoreMode score dual role f l x)) =
      (Kc * star Lc) * ∏ i, (w i (x i) : ℂ) *
        (score i (k i) (role i (x i)) * star (score i (l i) (role i (x i)))) := by
    rw [tensorScoreMode, tensorScoreMode, coordinateProductWeight]
    push_cast
    rw [star_mul, star_prod, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    change _ =
      (tensorScoreCoeff dual f k * star (tensorScoreCoeff dual f l)) * _
    ring
  simp only [hpoint]
  rw [← Finset.mul_sum]
  have hten := Fintype.prod_sum (fun (i : I) (s : S) =>
    (w i s : ℂ) * (score i (k i) (role i s) * star (score i (l i) (role i s))))
  rw [← hten]
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ l i := by
    by_contra! h
    exact hne (funext h)
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (hortho i _ _ hi), mul_zero]

/-- Every mode ignores coordinates outside its active support. -/
theorem tensorScoreMode_depends_on_support {I K A S : Type*}
    [Fintype I] [DecidableEq I] [DecidableEq K] [Fintype A]
    (score dual : I → K → A → ℂ) (role : I → S → A)
    (f : (I → A) → ℂ) (zero : K)
    (hzero : ∀ i a, score i zero a = 1) (k : I → K)
    (x y : I → S) (hxy : ∀ i ∈ scoreSupport zero k, x i = y i) :
    tensorScoreMode score dual role f k x = tensorScoreMode score dual role f k y := by
  unfold tensorScoreMode
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  by_cases h : k i = zero
  · simp [h, hzero]
  · exact congrArg (fun z => score i (k i) (role i z)) (hxy i (by simp [scoreSupport, h]))

end Green17
