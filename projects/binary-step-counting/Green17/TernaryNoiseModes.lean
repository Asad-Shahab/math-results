module
public import Green17.BiasedBitTensorNoise
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-! Exact finite ternary product-noise expansion. -/
public section
open scoped BigOperators
namespace Green17

@[expose] noncomputable def ternaryNoiseWeight (_ : Fin 3) : ℝ := 1/3

@[expose] noncomputable def ternaryNoiseKernel (θ : ℝ) (x y : Fin 3) : ℝ :=
  (if x=y then θ else 0)+(1-θ)*ternaryNoiseWeight y

@[expose] noncomputable def ternaryScaleA : ℝ := √((3:ℝ)/2)
@[expose] noncomputable def ternaryScaleB : ℝ := √((1:ℝ)/2)

@[expose] noncomputable def ternaryNoiseScore (k x : Fin 3) : ℝ :=
  if k = 0 then 1 else if k = 1 then
    (if x = 0 then ternaryScaleA else if x = 1 then -ternaryScaleA else 0)
  else (if x = 2 then -2*ternaryScaleB else ternaryScaleB)

theorem ternaryNoiseScore_orthogonal (k l : Fin 3) :
    (∑ x, ternaryNoiseWeight x * (ternaryNoiseScore k x * ternaryNoiseScore l x)) =
      if k=l then 1 else 0 := by
  have ha : ternaryScaleA^2 = 3/2 := Real.sq_sqrt (by norm_num)
  have hb : ternaryScaleB^2 = 1/2 := Real.sq_sqrt (by norm_num)
  fin_cases k <;> fin_cases l <;>
    norm_num [Fin.sum_univ_three,ternaryNoiseWeight,ternaryNoiseScore] <;> nlinarith

theorem ternaryNoiseScore_complete (x y : Fin 3) :
    (∑ k, ternaryNoiseWeight y*(ternaryNoiseScore k x * ternaryNoiseScore k y)) =
      if x=y then 1 else 0 := by
  have ha : ternaryScaleA^2 = 3/2 := Real.sq_sqrt (by norm_num)
  have hb : ternaryScaleB^2 = 1/2 := Real.sq_sqrt (by norm_num)
  fin_cases x <;> fin_cases y <;>
    norm_num [Fin.sum_univ_three,ternaryNoiseWeight,ternaryNoiseScore] <;> nlinarith

theorem ternaryNoiseScore_noise (θ : ℝ) (k x : Fin 3) :
    (∑ y, ternaryNoiseKernel θ x y * ternaryNoiseScore k y) =
      (if k = 0 then 1 else θ)*ternaryNoiseScore k x := by
  fin_cases k <;> fin_cases x <;>
    norm_num [Fin.sum_univ_three,ternaryNoiseWeight,ternaryNoiseScore,ternaryNoiseKernel] <;> ring

@[expose] noncomputable def ternaryWordScore {n : ℕ}
    (k x : Fin n → Fin 3) : ℝ := ∏ i, ternaryNoiseScore (k i) (x i)

@[expose] def ternaryWordDegree {n : ℕ} (k : Fin n → Fin 3) : ℕ :=
  (Finset.univ.filter fun i => k i ≠ 0).card

theorem ternaryWordScore_orthogonal 
    {n : ℕ} (k l : Fin n → Fin 3) :
    (∑ x, tensorWordMass (ternaryNoiseWeight) x * (ternaryWordScore k x * ternaryWordScore l x)) =
      if k=l then 1 else 0 := by
  classical
  simp only [tensorWordMass,ternaryWordScore,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i x => ternaryNoiseWeight x *
    (ternaryNoiseScore (k i) x * ternaryNoiseScore (l i) x))]
  simp only [ternaryNoiseScore_orthogonal]
  by_cases h : k=l
  · subst l
    simp
  · obtain ⟨i,hi⟩ : ∃ i, k i ≠ l i := by
      by_contra! contra
      exact h (funext contra)
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem ternaryWordScore_noise (θ : ℝ) {n : ℕ}
    (k x : Fin n → Fin 3) :
    (∑ y, tensorWordNoise (ternaryNoiseKernel θ) x y * ternaryWordScore k y) =
      θ^ternaryWordDegree k * ternaryWordScore k x := by
  simp only [tensorWordNoise,ternaryWordScore,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i y => ternaryNoiseKernel θ (x i) y * ternaryNoiseScore (k i) y)]
  simp only [ternaryNoiseScore_noise θ,Finset.prod_mul_distrib]
  congr 1
  change (∏ i, if k i = 0 then 1 else θ) = _
  have h (i : Fin n) : (if k i = 0 then 1 else θ) = if k i ≠ 0 then θ else 1 := by
    by_cases hi : k i = 0 <;> simp [hi]
  simp_rw [h]
  rw [Finset.prod_ite]
  simp [ternaryWordDegree]


theorem ternaryWordScore_complete {n : ℕ}
    (x y : Fin n → Fin 3) :
    (∑ k, tensorWordMass (ternaryNoiseWeight) y *
      (ternaryWordScore k x * ternaryWordScore k y)) =
      if x=y then 1 else 0 := by
  classical
  simp only [tensorWordMass,ternaryWordScore,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i k => ternaryNoiseWeight (y i) *
    (ternaryNoiseScore k (x i) * ternaryNoiseScore k (y i)))]
  simp only [ternaryNoiseScore_complete]
  by_cases h : x=y
  · subst y
    simp
  · obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! contra
      exact h (funext contra)
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

@[expose] noncomputable def ternaryWordCoeff {n : ℕ}
    (f : (Fin n → Fin 3) → ℝ) (k : Fin n → Fin 3) : ℝ :=
  ∑ x, tensorWordMass (ternaryNoiseWeight) x * f x * ternaryWordScore k x

theorem ternaryWordScore_expansion {n : ℕ}
    (f : (Fin n → Fin 3) → ℝ) (x : Fin n → Fin 3) :
    f x = ∑ k, ternaryWordCoeff f k * ternaryWordScore k x := by
  classical
  symm
  unfold ternaryWordCoeff
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ y, f y * (∑ k, tensorWordMass (ternaryNoiseWeight) y *
      (ternaryWordScore k x * ternaryWordScore k y)) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by simp [ternaryWordScore_complete]

theorem ternaryWordCoeff_parseval {n : ℕ}
    (f : (Fin n → Fin 3) → ℝ) :
    (∑ x, tensorWordMass (ternaryNoiseWeight) x * (f x)^2) = ∑ k, (ternaryWordCoeff f k)^2 := by
  classical
  let c := ternaryWordCoeff f
  let u := tensorWordMass (n := n) (ternaryNoiseWeight)
  let φ := ternaryWordScore (n := n)
  calc
    _ = ∑ x, u x * (f x * ∑ k, c k*φ k x) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← ternaryWordScore_expansion f x,pow_two]
    _ = ∑ k, c k * ∑ x, u x*f x*φ k x := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [pow_two]
      rfl

theorem ternaryWordNoise_expansion (θ : ℝ) {n : ℕ}
    (f : (Fin n → Fin 3) → ℝ) (x : Fin n → Fin 3) :
    (∑ y, tensorWordNoise (ternaryNoiseKernel θ) x y * f y) =
      ∑ k, (θ^ternaryWordDegree k * ternaryWordCoeff f k) * ternaryWordScore k x := by
  let c := ternaryWordCoeff f
  let K := tensorWordNoise (n := n) (ternaryNoiseKernel θ)
  calc
    _ = ∑ y, K x y * ∑ k, c k * ternaryWordScore k y := by
      apply Finset.sum_congr rfl
      intro y _
      rw [← ternaryWordScore_expansion f y]
    _ = ∑ k, c k * ∑ y, K x y * ternaryWordScore k y := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      simp only [K,ternaryWordScore_noise θ]
      exact Finset.sum_congr rfl fun _ _ => by dsimp [c]; ring


theorem ternaryWordNoise_bilinear (θ : ℝ) {n : ℕ}
    (f g : (Fin n → Fin 3) → ℝ) :
    (∑ x, tensorWordMass (ternaryNoiseWeight) x * f x *
      (∑ y, tensorWordNoise (ternaryNoiseKernel θ) x y * g y)) =
      ∑ k, θ^ternaryWordDegree k * ternaryWordCoeff f k * ternaryWordCoeff g k := by
  simp_rw [ternaryWordNoise_expansion θ g]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold ternaryWordCoeff
  apply Finset.sum_congr rfl
  intro k _
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

end Green17
