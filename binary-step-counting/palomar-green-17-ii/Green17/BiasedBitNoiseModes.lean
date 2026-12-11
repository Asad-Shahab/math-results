module
public import Green17.BiasedBitTensorNoise
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Exact product noise eigenmodes and their biased orthogonality. -/
public section
open scoped BigOperators
namespace Green17

@[expose] noncomputable def biasedBitScore (p : ℝ) (k x : Bool) : ℝ :=
  if k then (realBit x-p)/√(p*(1-p)) else 1

theorem biasedBitScore_orthogonal (p : ℝ) (hp : 0 < p) (hp1 : p < 1) (k l : Bool) :
    (∑ x, bernoulliBitMass p x * (biasedBitScore p k x * biasedBitScore p l x)) =
      if k=l then 1 else 0 := by
  have hpq : 0 < p*(1-p) := mul_pos hp (sub_pos.mpr hp1)
  have hs : √(p*(1-p)) ≠ 0 := (Real.sqrt_pos.mpr hpq).ne'
  have hs2 : (√(p*(1-p)))^2 = p*(1-p) := Real.sq_sqrt hpq.le
  cases k <;> cases l
  all_goals
    simp only [Fintype.sum_bool,biasedBitScore,bernoulliBitMass,realBit,ite_true, Bool.false_eq_true,
      ite_false,zero_sub,one_mul,mul_one, Bool.true_eq_false]
  · ring
  · field_simp; ring
  · field_simp; ring
  · rw [← pow_two,← pow_two,div_pow,div_pow,hs2]
    field_simp [sub_ne_zero.mpr (ne_of_gt hp1)]
    ring

theorem biasedBitScore_noise (p θ : ℝ) (hp : 0 < p) (hp1 : p < 1) (k x : Bool) :
    (∑ y, bitNoiseKernel p θ x y * biasedBitScore p k y) =
      (if k then θ else 1)*biasedBitScore p k x := by
  have hpq : 0 < p*(1-p) := mul_pos hp (sub_pos.mpr hp1)
  have hs : √(p*(1-p)) ≠ 0 := (Real.sqrt_pos.mpr hpq).ne'
  cases k <;> cases x <;>
    simp [biasedBitScore,bitNoiseKernel,bernoulliBitMass,realBit] <;>
    field_simp <;> ring

@[expose] noncomputable def biasedWordScore (p : ℝ) {n : ℕ}
    (k x : Fin n → Bool) : ℝ := ∏ i, biasedBitScore p (k i) (x i)

@[expose] def biasedWordDegree {n : ℕ} (k : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => k i = true).card

theorem biasedWordScore_orthogonal (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    {n : ℕ} (k l : Fin n → Bool) :
    (∑ x, tensorWordMass (bernoulliBitMass p) x * (biasedWordScore p k x * biasedWordScore p l x)) =
      if k=l then 1 else 0 := by
  classical
  simp only [tensorWordMass,biasedWordScore,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i x => bernoulliBitMass p x *
    (biasedBitScore p (k i) x * biasedBitScore p (l i) x))]
  simp only [biasedBitScore_orthogonal p hp hp1]
  by_cases h : k=l
  · subst l
    simp
  · obtain ⟨i,hi⟩ : ∃ i, k i ≠ l i := by
      by_contra! contra
      exact h (funext contra)
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem biasedWordScore_noise (p θ : ℝ) (hp : 0 < p) (hp1 : p < 1) {n : ℕ}
    (k x : Fin n → Bool) :
    (∑ y, tensorWordNoise (bitNoiseKernel p θ) x y * biasedWordScore p k y) =
      θ^biasedWordDegree k * biasedWordScore p k x := by
  simp only [tensorWordNoise,biasedWordScore,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i y => bitNoiseKernel p θ (x i) y * biasedBitScore p (k i) y)]
  simp only [biasedBitScore_noise p θ hp hp1,Finset.prod_mul_distrib]
  congr 1
  change (∏ i, if k i = true then θ else 1) = _
  rw [Finset.prod_ite]
  simp [biasedWordDegree]


theorem biasedBitScore_complete (p : ℝ) (hp : 0 < p) (hp1 : p < 1) (x y : Bool) :
    (∑ k, bernoulliBitMass p y*(biasedBitScore p k x * biasedBitScore p k y)) =
      if x=y then 1 else 0 := by
  have hpq : 0 < p*(1-p) := mul_pos hp (sub_pos.mpr hp1)
  have hs : √(p*(1-p)) ≠ 0 := (Real.sqrt_pos.mpr hpq).ne'
  have hs2 : √(p*(1-p))*√(p*(1-p)) = p*(1-p) := Real.mul_self_sqrt hpq.le
  cases x <;> cases y
  all_goals
    simp only [Fintype.sum_bool,biasedBitScore,bernoulliBitMass,realBit,ite_true, Bool.false_eq_true,
      ite_false,zero_sub,mul_one, Bool.true_eq_false]
    rw [div_mul_div_comm,hs2]
    field_simp [sub_ne_zero.mpr (ne_of_gt hp1)]
    ring

theorem biasedWordScore_complete (p : ℝ) (hp : 0 < p) (hp1 : p < 1) {n : ℕ}
    (x y : Fin n → Bool) :
    (∑ k, tensorWordMass (bernoulliBitMass p) y *
      (biasedWordScore p k x * biasedWordScore p k y)) =
      if x=y then 1 else 0 := by
  classical
  simp only [tensorWordMass,biasedWordScore,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i k => bernoulliBitMass p (y i) *
    (biasedBitScore p k (x i) * biasedBitScore p k (y i)))]
  simp only [biasedBitScore_complete p hp hp1]
  by_cases h : x=y
  · subst y
    simp
  · obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! contra
      exact h (funext contra)
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

@[expose] noncomputable def biasedWordCoeff (p : ℝ) {n : ℕ}
    (f : (Fin n → Bool) → ℝ) (k : Fin n → Bool) : ℝ :=
  ∑ x, tensorWordMass (bernoulliBitMass p) x * f x * biasedWordScore p k x

theorem biasedWordScore_expansion (p : ℝ) (hp : 0 < p) (hp1 : p < 1) {n : ℕ}
    (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    f x = ∑ k, biasedWordCoeff p f k * biasedWordScore p k x := by
  classical
  symm
  unfold biasedWordCoeff
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ y, f y * (∑ k, tensorWordMass (bernoulliBitMass p) y *
      (biasedWordScore p k x * biasedWordScore p k y)) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by simp [biasedWordScore_complete p hp hp1]

theorem biasedWordCoeff_parseval (p : ℝ) (hp : 0 < p) (hp1 : p < 1) {n : ℕ}
    (f : (Fin n → Bool) → ℝ) :
    (∑ x, tensorWordMass (bernoulliBitMass p) x * (f x)^2) = ∑ k, (biasedWordCoeff p f k)^2 := by
  classical
  let c := biasedWordCoeff p f
  let u := tensorWordMass (n := n) (bernoulliBitMass p)
  let φ := biasedWordScore (n := n) p
  calc
    _ = ∑ x, u x * (f x * ∑ k, c k*φ k x) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← biasedWordScore_expansion p hp hp1 f x,pow_two]
    _ = ∑ k, c k * ∑ x, u x*f x*φ k x := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [pow_two]
      rfl

theorem biasedWordNoise_expansion (p θ : ℝ) (hp : 0 < p) (hp1 : p < 1) {n : ℕ}
    (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    (∑ y, tensorWordNoise (bitNoiseKernel p θ) x y * f y) =
      ∑ k, (θ^biasedWordDegree k * biasedWordCoeff p f k) * biasedWordScore p k x := by
  let c := biasedWordCoeff p f
  let K := tensorWordNoise (n := n) (bitNoiseKernel p θ)
  calc
    _ = ∑ y, K x y * ∑ k, c k * biasedWordScore p k y := by
      apply Finset.sum_congr rfl
      intro y _
      rw [← biasedWordScore_expansion p hp hp1 f y]
    _ = ∑ k, c k * ∑ y, K x y * biasedWordScore p k y := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      simp only [K,biasedWordScore_noise p θ hp hp1]
      exact Finset.sum_congr rfl fun _ _ => by dsimp [c]; ring


theorem biasedWordNoise_bilinear (p θ : ℝ) (hp : 0 < p) (hp1 : p < 1) {n : ℕ}
    (f g : (Fin n → Bool) → ℝ) :
    (∑ x, tensorWordMass (bernoulliBitMass p) x * f x *
      (∑ y, tensorWordNoise (bitNoiseKernel p θ) x y * g y)) =
      ∑ k, θ^biasedWordDegree k * biasedWordCoeff p f k * biasedWordCoeff p g k := by
  simp_rw [biasedWordNoise_expansion p θ hp hp1 g]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold biasedWordCoeff
  apply Finset.sum_congr rfl
  intro k _
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

end Green17
