module
public import Green17.HeterogeneousQuartic

public section
open scoped BigOperators
namespace Green17

section Modes
variable {X K : Type*} [Fintype X] [Fintype K] [DecidableEq K] [Zero K]
  {n : ℕ}

@[expose] noncomputable def varyingWordMode
    (φ : Fin n → K → X → ℝ) (k : Fin n → K) (x : Fin n → X) : ℝ :=
  ∏ i, φ i (k i) (x i)

@[expose] def varyingDegree (k : Fin n → K) : ℕ :=
  (Finset.univ.filter fun i => k i ≠ 0).card

theorem varyingWordMode_orthogonal
    (u : Fin n → X → ℝ) (φ : Fin n → K → X → ℝ)
    (hφ : ∀ i k l, (∑ x, u i x * (φ i k x * φ i l x)) = if k=l then 1 else 0)
    (k l : Fin n → K) :
    (∑ x, varyingWordMass u x * (varyingWordMode φ k x * varyingWordMode φ l x)) =
      if k=l then 1 else 0 := by
  classical
  simp only [varyingWordMass, varyingWordMode, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i x => u i x * (φ i (k i) x * φ i (l i) x))]
  simp only [hφ]
  by_cases h : k=l
  · subst l
    simp
  · obtain ⟨i, hi⟩ : ∃ i, k i ≠ l i := by
      by_contra! contra
      exact h (funext contra)
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem varyingWordMode_noise
    (T : Fin n → X → X → ℝ) (φ : Fin n → K → X → ℝ) (θ : ℝ)
    (hφ : ∀ i k x, (∑ y, T i x y * φ i k y) =
      (if k = 0 then 1 else θ) * φ i k x)
    (k : Fin n → K) (x : Fin n → X) :
    (∑ y, varyingWordKernel T x y * varyingWordMode φ k y) =
      θ ^ varyingDegree k * varyingWordMode φ k x := by
  simp only [varyingWordKernel, varyingWordMode, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i y => T i (x i) y * φ i (k i) y)]
  simp only [hφ, Finset.prod_mul_distrib]
  congr 1
  have h (i : Fin n) : (if k i = 0 then 1 else θ) = if k i ≠ 0 then θ else 1 := by
    by_cases hi : k i = 0 <;> simp [hi]
  simp_rw [h]
  rw [Finset.prod_ite]
  simp [varyingDegree]

theorem varyingModeSum_energy (u : Fin n → X → ℝ) (φ : Fin n → K → X → ℝ)
    (hφ : ∀ i k l, (∑ x, u i x * (φ i k x * φ i l x)) = if k=l then 1 else 0)
    (c : (Fin n → K) → ℝ) :
    (∑ x, varyingWordMass u x * (∑ k, c k * varyingWordMode φ k x)^2) =
      ∑ k, (c k)^2 := by
  classical
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  calc
    _ = ∑ l, (c k * c l) * ∑ x, varyingWordMass u x *
      (varyingWordMode φ k x * varyingWordMode φ l x) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = c k * c k := by
      simp only [varyingWordMode_orthogonal u φ hφ, mul_ite, mul_one, mul_zero]
      simp

theorem varyingModeSum_noise (T : Fin n → X → X → ℝ) (φ : Fin n → K → X → ℝ) (θ : ℝ)
    (hφ : ∀ i k x, (∑ y, T i x y * φ i k y) =
      (if k = 0 then 1 else θ) * φ i k x)
    (c : (Fin n → K) → ℝ) (x : Fin n → X) :
    (∑ y, varyingWordKernel T x y * (∑ k, c k * varyingWordMode φ k y)) =
      ∑ k, (θ ^ varyingDegree k * c k) * varyingWordMode φ k x := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = c k * ∑ y, varyingWordKernel T x y * varyingWordMode φ k y := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [varyingWordMode_noise T φ θ hφ]; ring

/-- Fixed-degree fourth moments on finite heterogeneous product laws, without
requiring that the chosen modes exhaust any one-site state space. -/
theorem varyingDegreeQuartic (u : Fin n → X → ℝ)
    (T : Fin n → X → X → ℝ) (φ : Fin n → K → X → ℝ)
    (θ : ℝ) (ht : 0 < θ) (ht1 : θ ≤ 1)
    (hu : ∀ i x, 0 ≤ u i x)
    (hT : ∀ i (f : X → ℝ),
      (∑ a, u i a * (∑ b, T i a b * f b)^4) ≤ (∑ b, u i b * (f b)^2)^2)
    (hφ : ∀ i k l, (∑ x, u i x * (φ i k x * φ i l x)) = if k=l then 1 else 0)
    (hmode : ∀ i k x, (∑ y, T i x y * φ i k y) =
      (if k = 0 then 1 else θ) * φ i k x)
    (d : ℕ) (c : (Fin n → K) → ℝ) (hc : ∀ k, d < varyingDegree k → c k = 0) :
    (∑ x, varyingWordMass u x * (∑ k, c k * varyingWordMode φ k x)^4) ≤
      ((θ⁻¹)^(2*d) * ∑ k, (c k)^2)^2 := by
  let b : (Fin n → K) → ℝ := fun k => (θ⁻¹)^varyingDegree k * c k
  have h := varyingWordKernel_quartic u T hu hT (fun x => ∑ k, b k * varyingWordMode φ k x)
  have hcancel (k : Fin n → K) : θ ^ varyingDegree k * b k = c k := by
    dsimp [b]
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ ht.ne', one_pow, one_mul]
  simp_rw [varyingModeSum_noise T φ θ hmode, hcancel, varyingModeSum_energy u φ hφ] at h
  refine h.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun k _ => sq_nonneg (b k)) ?_ 2)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  by_cases hd : varyingDegree k ≤ d
  · dsimp [b]
    rw [mul_pow, ← pow_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg (c k))
    exact pow_le_pow_right₀ ((one_le_inv₀ ht).2 ht1) (by omega)
  · simp [b, hc k (lt_of_not_ge hd)]

/-- On a product of finite one-site laws, orthonormality and a constant
zero mode give all eigenvalue hypotheses for the degree quartic estimate. -/
theorem varyingDegreeResampleQuartic [DecidableEq X] (u : Fin n → X → ℝ)
    (φ : Fin n → K → X → ℝ) {m θ : ℝ} (hm : 0 < m) (ht : 0 < θ)
    (hu : ∀ i x, m ≤ u i x) (hmass : ∀ i, ∑ x, u i x = 1)
    (htm : θ ≤ m) (hts : θ ≤ 1/4)
    (hzero : ∀ i x, φ i 0 x = 1)
    (hφ : ∀ i k l, (∑ x, u i x * (φ i k x * φ i l x)) = if k=l then 1 else 0)
    (d : ℕ) (c : (Fin n → K) → ℝ) (hc : ∀ k, d < varyingDegree k → c k = 0) :
    (∑ x, varyingWordMass u x * (∑ k, c k * varyingWordMode φ k x)^4) ≤
      ((θ⁻¹)^(2*d) * ∑ k, (c k)^2)^2 := by
  apply varyingDegreeQuartic u (fun i => FiniteAlphabetNoise.kernel (u i) θ) φ θ ht
    (by linarith) (fun i x => hm.le.trans (hu i x)) _ hφ _ d c hc
  · intro i f
    simpa only [FiniteAlphabetNoise.kernel_apply] using
      FiniteAlphabetNoise.resample_quartic_le (u i) m θ hm (hu i) (hmass i) ht.le htm hts f
  · intro i k x
    have ha : FiniteAlphabetNoise.average (u i) (φ i k) = if k = 0 then 1 else 0 := by
      simpa only [FiniteAlphabetNoise.average, hzero, mul_one] using hφ i k 0
    rw [FiniteAlphabetNoise.kernel_apply, FiniteAlphabetNoise.resample, ha]
    by_cases hk : k = 0
    · subst k
      simp [hzero]
    · simp [hk]

#print axioms varyingDegreeResampleQuartic
#print axioms varyingDegreeQuartic
end Modes
end Green17
