module
public import Green17.OneSiteHypercontractive

/-! A uniform real one-site 2→4 inequality for any finite full-support
alphabet. The retention depends only on the least coordinate mass. -/
public section
open scoped BigOperators Real
namespace Green17
namespace FiniteAlphabetNoise

variable {X : Type*} [Fintype X]

@[expose] noncomputable def average (μ f : X → ℝ) : ℝ := ∑ x, μ x * f x

@[expose] noncomputable def resample (μ : X → ℝ) (θ : ℝ) (f : X → ℝ) (x : X) : ℝ :=
  average μ f + θ * (f x - average μ f)

@[expose] noncomputable def kernel [DecidableEq X] (μ : X → ℝ) (θ : ℝ) (x y : X) : ℝ :=
  (if x = y then θ else 0) + (1-θ)*μ y

theorem kernel_apply [DecidableEq X] (μ : X → ℝ) (θ : ℝ) (f : X → ℝ) (x : X) :
    (∑ y, kernel μ θ x y * f y) = resample μ θ f x := by
  unfold kernel resample average
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_assoc, ← Finset.mul_sum]
  ring

theorem uniform_quartic_moments (μ φ : X → ℝ) (m θ : ℝ)
    (hm : 0 < m) (hμ : ∀ x, m ≤ μ x)
    (hθ : 0 ≤ θ) (hθm : θ ≤ m) (hθ₁ : θ ≤ 1)
    (hunit : (∑ x, μ x * (φ x)^2) = 1) :
    θ * |∑ x, μ x * (φ x)^3| ≤ 1 ∧
      θ^2 * (∑ x, μ x * (φ x)^4) ≤ 1 := by
  have hμ₀ (x : X) : 0 ≤ μ x := hm.le.trans (hμ x)
  have one_x (x : X) : μ x * (φ x)^2 ≤ 1 := by
    rw [← hunit]
    exact Finset.single_le_sum (fun i _ => mul_nonneg (hμ₀ i) (sq_nonneg _)) (Finset.mem_univ x)
  have scaled_sq (x : X) : θ^2 * (φ x)^2 ≤ 1 := by
    have hh : θ^2 ≤ θ := by simpa [pow_two] using mul_le_of_le_one_right hθ hθ₁
    exact (mul_le_mul_of_nonneg_right ((hh.trans hθm).trans (hμ x)) (sq_nonneg _)).trans (one_x x)
  have scaled_abs (x : X) : θ * |φ x| ≤ 1 := by
    apply (sq_le_sq₀ (by positivity) (by norm_num : 0 ≤ (1:ℝ))).1
    simpa only [mul_pow, sq_abs, one_pow] using scaled_sq x
  constructor
  · apply (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hθ).trans
    rw [Finset.mul_sum,← hunit]
    apply Finset.sum_le_sum
    intro x _
    calc
      _ = (μ x * (φ x)^2) * (θ * |φ x|) := by
        rw [abs_mul, abs_of_nonneg (hμ₀ x), abs_pow, pow_succ', sq_abs]
        ring
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg (hμ₀ x) (sq_nonneg _)) (scaled_abs x)
  · rw [Finset.mul_sum,← hunit]
    apply Finset.sum_le_sum
    intro x _
    calc
      _ = (μ x * (φ x)^2) * (θ^2 * (φ x)^2) := by ring
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg (hμ₀ x) (sq_nonneg _)) (scaled_sq x)

/-- Every retention at most both 1/4 and the least mass contracts the
real fourth moment into the squared second moment. -/
theorem resample_quartic_le (μ : X → ℝ) (m θ : ℝ)
    (hm : 0 < m) (hμ : ∀ x, m ≤ μ x) (hmass : ∑ x, μ x = 1)
    (hθ : 0 ≤ θ) (hθm : θ ≤ m) (hθs : θ ≤ 1/4) (f : X → ℝ) :
    (∑ x, μ x * (resample μ θ f x)^4) ≤ (∑ x, μ x * (f x)^2)^2 := by
  let a := average μ f
  let g (x : X) := f x-a
  let V := ∑ x, μ x * (g x)^2
  have hμp (x : X) : 0 < μ x := hm.trans_le (hμ x)
  have hz : (∑ x, μ x * g x) = 0 := by
    simp only [g, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmass, one_mul]
    exact sub_self a
  have hV : 0 ≤ V := Finset.sum_nonneg fun i _ => mul_nonneg (hμp i).le (sq_nonneg _)
  have henergy : (∑ x, μ x * (f x)^2) = a^2 + V := by
    have hg (x : X) : μ x * (f x)^2 = a^2*μ x + (2*a)*(μ x*g x) + μ x*(g x)^2 := by
      dsimp [g]
      ring
    simp_rw [hg]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hmass, hz, mul_zero, mul_one,
      add_zero, V]
  by_cases h0 : V = 0
  · have hg (x : X) : g x = 0 := by
      have hs := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => mul_nonneg (hμp i).le (sq_nonneg (g i)))).mp h0 x (Finset.mem_univ x)
      exact mul_self_eq_zero.mp (by
        simpa only [pow_two] using (mul_eq_zero.mp hs).resolve_left (hμp x).ne')
    have hr (x : X) : resample μ θ f x = a := by
      change a + θ * g x = a
      rw [hg, mul_zero, add_zero]
    simp only [hr, henergy, h0, add_zero, ← Finset.sum_mul, hmass, one_mul]
    rw [← pow_mul]
  · let b := √V
    let φ (x : X) := g x / b
    have hb : 0 < b := Real.sqrt_pos.mpr (lt_of_le_of_ne hV (Ne.symm h0))
    have hb₂ : b^2 = V := Real.sq_sqrt hV
    have hφ₁ : (∑ x, μ x * φ x) = 0 := by
      simp only [φ, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul, hz, zero_mul]
    have hφ₂ : (∑ x, μ x * (φ x)^2) = 1 := by
      simp only [φ, div_pow, hb₂]
      simp only [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
      exact mul_inv_cancel₀ h0
    obtain ⟨h3,h4⟩ := uniform_quartic_moments μ φ m θ hm hμ hθ hθm (by linarith) hφ₂
    have hcalc := oneSite_centered_quartic_bound μ φ a b θ hmass hφ₁ hφ₂ hθ hθs h3 h4
    have hr (x : X) : resample μ θ f x = a + θ*b*φ x := by
      change a + θ * g x = _
      dsimp only [φ]
      field_simp [hb.ne']
    simpa only [← hr, henergy, hb₂] using hcalc

/-- A single retention works simultaneously for every real-valued test on the alphabet. -/
theorem exists_uniform_resample_quartic (μ : X → ℝ) (hp : ∀ x, 0 < μ x)
    (hmass : ∑ x, μ x = 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1/4 ∧ ∀ f : X → ℝ,
      (∑ x, μ x * (resample μ θ f x)^4) ≤ (∑ x, μ x * (f x)^2)^2 := by
  classical
  have hu : (Finset.univ : Finset X).Nonempty := by
    by_contra! hh
    rw [hh, Finset.sum_empty] at hmass
    norm_num at hmass
  obtain ⟨x,_,hx⟩ := Finset.exists_min_image Finset.univ μ hu
  let θ := min (μ x) (1/4)
  have ht : 0 < θ := lt_min (hp x) (by norm_num)
  have hs : θ ≤ 1/4 := min_le_right _ _
  exact ⟨θ,ht,hs,resample_quartic_le μ (μ x) θ (hp x) (fun y => hx y (Finset.mem_univ y))
    hmass ht.le (min_le_left _ _) hs⟩


/-- Matrix-kernel API for tensorization. -/
theorem exists_uniform_kernel_quartic [DecidableEq X] (μ : X → ℝ)
    (hp : ∀ x, 0 < μ x) (hmass : ∑ x, μ x = 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ f : X → ℝ,
      (∑ x, μ x * (∑ y, kernel μ θ x y * f y)^4) ≤ (∑ x, μ x * (f x)^2)^2 := by
  obtain ⟨θ,hθ,hθs,H⟩ := exists_uniform_resample_quartic μ hp hmass
  refine ⟨θ,hθ,by linarith,fun f => ?_⟩
  simpa only [kernel_apply] using H f

#print axioms exists_uniform_kernel_quartic
#print axioms resample_quartic_le
#print axioms exists_uniform_resample_quartic
end FiniteAlphabetNoise
end Green17

