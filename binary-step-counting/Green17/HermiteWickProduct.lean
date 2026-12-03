module
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import Mathlib.Tactic.Ring

/-! Exact probabilists' Hermite lowering and multiplication, over ℤ. -/
public section
open Finset
open scoped BigOperators
namespace Green17
namespace HermiteWick
open Polynomial

@[expose] noncomputable def raise : Polynomial ℤ →ₗ[ℤ] Polynomial ℤ where
  toFun p := X*p - derivative p
  map_add' p q := by simp only [mul_add,map_add]; ring
  map_smul' c p := by
    simp only [map_smul, smul_sub, mul_smul_comm, RingHom.id_apply]

@[simp] theorem raise_apply (p : Polynomial ℤ) : raise p = X*p - derivative p := rfl

theorem derivative_raise (p : Polynomial ℤ) :
    derivative (raise p) = raise (derivative p) + p := by
  simp only [raise_apply,map_sub,derivative_mul,derivative_X,one_mul]
  ring

theorem raise_hermite (n : ℕ) : raise (hermite n) = hermite (n+1) := by
  rw [raise_apply,hermite_succ]

/-- The derivative is the usual Hermite lowering operator. -/
theorem derivative_hermite_succ (n : ℕ) :
    derivative (hermite (n+1)) = (n+1) • hermite n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← raise_hermite, derivative_raise, ih, map_nsmul, raise_hermite]
    simp only [add_nsmul,one_nsmul]

theorem derivative_hermite (n : ℕ) :
    derivative (hermite n) = n • hermite (n-1) := by
  cases n with
  | zero => simp
  | succ n => exact derivative_hermite_succ n

theorem raise_iterate_nsmul (d c : ℕ) (p : Polynomial ℤ) :
    (raise : Polynomial ℤ → Polynomial ℤ)^[d] (c • p) =
      c • (raise : Polynomial ℤ → Polynomial ℤ)^[d] p := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,map_nsmul]

theorem raise_iterate_hermite (d n : ℕ) :
    (raise : Polynomial ℤ → Polynomial ℤ)^[d] (hermite n) = hermite (n+d) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply',ih,raise_hermite]; rfl

theorem derivative_iterate_hermite (n k : ℕ) :
    (derivative : Polynomial ℤ → Polynomial ℤ)^[k] (hermite n) =
      n.descFactorial k • hermite (n-k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,map_nsmul,derivative_hermite,smul_smul,Nat.descFactorial_succ]
    rw [Nat.mul_comm (n.descFactorial k)]
    congr 2

/-- Leibniz in raising-operator form. -/
theorem hermite_mul_succ_rule (n : ℕ) (p : Polynomial ℤ) :
    hermite (n+1) * p = raise (hermite n * p) + hermite n * derivative p := by
  rw [hermite_succ,raise_apply,derivative_mul]
  ring


/-- Exact normal-order formula for multiplication by a Hermite polynomial.
Unlike the specialization to another Hermite polynomial, it works against
any polynomial on the right. -/
theorem hermite_mul_normal_order (m : ℕ) (p : Polynomial ℤ) :
    hermite m * p =
      ∑ k ∈ range (m+1), m.choose k •
        (raise : Polynomial ℤ → Polynomial ℤ)^[m-k]
          ((derivative : Polynomial ℤ → Polynomial ℤ)^[k] p) := by
  induction m generalizing p with
  | zero => simp
  | succ m ih =>
    rw [hermite_mul_succ_rule,ih p,ih (derivative p),map_sum]
    simp_rw [map_nsmul]
    let F (k : ℕ) := (raise : Polynomial ℤ → Polynomial ℤ)^[m+1-k]
      ((derivative : Polynomial ℤ → Polynomial ℤ)^[k] p)
    have hr :
        (∑ k ∈ range (m+1), m.choose k •
          raise ((raise : Polynomial ℤ → Polynomial ℤ)^[m-k]
            ((derivative : Polynomial ℤ → Polynomial ℤ)^[k] p))) =
        ∑ k ∈ range (m+2), m.choose k • F k := by
      rw [sum_range_succ (fun k => m.choose k • F k) (m+1)]
      have hz : m.choose (m+1) = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m)
      rw [hz,zero_nsmul,add_zero]
      apply sum_congr rfl
      intro k hk
      have hh : m+1-k = m-k+1 := by have := mem_range.mp hk; omega
      simp only [F,hh,Function.iterate_succ_apply']
    have hd :
        (∑ k ∈ range (m+1), m.choose k •
          (raise : Polynomial ℤ → Polynomial ℤ)^[m-k]
            ((derivative : Polynomial ℤ → Polynomial ℤ)^[k] (derivative p))) =
        ∑ k ∈ range (m+2), (if k = 0 then 0 else m.choose (k-1)) • F k := by
      rw [sum_range_succ' (fun k => (if k = 0 then 0 else m.choose (k-1)) • F k) (m+1)]
      simp only [ite_true,zero_nsmul,add_zero]
      apply sum_congr rfl
      intro k hk
      simp only [Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel,F,Nat.add_sub_add_right]
      rw [Function.iterate_succ_apply]
    rw [hr,hd,←sum_add_distrib]
    apply sum_congr rfl
    intro k _
    change m.choose k • F k + (if k = 0 then 0 else m.choose (k-1)) • F k =
      (m+1).choose k • F k
    rw [←add_nsmul]
    congr 1
    cases k with
    | zero => simp
    | succ k => simp only [Nat.succ_ne_zero,ite_false,Nat.succ_sub_one,Nat.choose_succ_succ]; ac_rfl


/-- Full one-label Wick/Hermite product formula, with the exact slot-count
coefficient k! choose(m,k) choose(n,k). -/
theorem hermite_mul_linearization (m n : ℕ) :
    hermite m * hermite n =
      ∑ k ∈ range (min m n+1),
        (k.factorial * m.choose k * n.choose k) • hermite (m+n-2*k) := by
  rw [hermite_mul_normal_order]
  calc
    _ = ∑ k ∈ range (m+1),
        (k.factorial * m.choose k * n.choose k) • hermite ((n-k)+(m-k)) := by
      apply sum_congr rfl
      intro k _
      rw [derivative_iterate_hermite,raise_iterate_nsmul,raise_iterate_hermite,
        smul_smul,Nat.descFactorial_eq_factorial_mul_choose]
      congr 1
      ac_rfl
    _ = ∑ k ∈ range (min m n+1),
        (k.factorial * m.choose k * n.choose k) • hermite ((n-k)+(m-k)) := by
      symm
      apply sum_subset (range_mono (by omega : min m n+1 ≤ m+1))
      intro k hk hnot
      have hm : k < m+1 := mem_range.mp hk
      have hn : n < k := by
        have h : ¬ k < min m n+1 := fun h => hnot (mem_range.mpr h)
        omega
      rw [Nat.choose_eq_zero_of_lt hn,mul_zero,zero_nsmul]
    _ = _ := by
      apply sum_congr rfl
      intro k hk
      congr 2
      have hh := mem_range.mp hk
      omega

/-- The same exact identity at any evaluation point in a commutative ring,
including the real Gaussian score used for chaos expansions. -/
theorem eval₂_hermite_mul_linearization {R : Type*} [CommRing R] (x : R) (m n : ℕ) :
    (hermite m).eval₂ (Int.castRingHom R) x * (hermite n).eval₂ (Int.castRingHom R) x =
      ∑ k ∈ range (min m n+1), (k.factorial * m.choose k * n.choose k : ℕ) •
        (hermite (m+n-2*k)).eval₂ (Int.castRingHom R) x := by
  let e := eval₂RingHom (Int.castRingHom R) x
  change e (hermite m) * e (hermite n) = _
  rw [← map_mul,hermite_mul_linearization,map_sum]
  simp only [map_nsmul]
  rfl


@[expose] noncomputable def hermiteAt {R : Type*} [CommRing R] (n : ℕ) (x : R) : R :=
  (hermite n).eval₂ (Int.castRingHom R) x

/-- Coordinatewise Hermite products expand over the independent choices of
the contraction counts at each coordinate. -/
theorem multivariate_hermite_mul_linearization {I R : Type*}
    [Fintype I] [DecidableEq I] [CommRing R] (m n : I → ℕ) (x : I → R) :
    (∏ i, hermiteAt (m i) (x i)) * (∏ i, hermiteAt (n i) (x i)) =
      ∑ k : (i : I) → Fin (min (m i) (n i)+1),
        (∏ i, ((k i).val.factorial * (m i).choose (k i).val * (n i).choose (k i).val : ℕ) •
          hermiteAt (m i+n i-2*(k i).val) (x i)) := by
  rw [← prod_mul_distrib, ← Fintype.prod_sum
    (fun (i : I) (k : Fin (min (m i) (n i)+1)) =>
      (k.val.factorial * (m i).choose k.val * (n i).choose k.val : ℕ) •
        hermiteAt (m i+n i-2*k.val) (x i))]
  apply prod_congr rfl
  intro i _
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ =>
    (k.factorial * (m i).choose k * (n i).choose k) • hermiteAt (m i+n i-2*k) (x i))]
  exact eval₂_hermite_mul_linearization (x i) (m i) (n i)

#print axioms multivariate_hermite_mul_linearization
#print axioms hermite_mul_linearization
#print axioms eval₂_hermite_mul_linearization
#print axioms hermite_mul_normal_order
#print axioms derivative_iterate_hermite
#print axioms hermite_mul_succ_rule
end HermiteWick
end Green17
