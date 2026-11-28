module
public import Green17.TernaryNoiseModes

/-! A finite ternary small-set bound from the one-site quartic premise and exact spectrum. -/
public section
open scoped BigOperators
namespace Green17
open Classical

private theorem weighted_indicator_fourth {X : Type*} [Fintype X]
    (w : X → ℝ) (A : X → Prop) (h : X → ℝ) (hw : ∀ x, 0 ≤ w x) :
    let μ := ∑ x, if A x then w x else 0
    |∑ x, (if A x then w x else 0) * h x|^4 ≤ μ^3 * ∑ x, w x * (h x)^4 := by
  dsimp only
  let v (x : X) := if A x then w x else 0
  let μ := ∑ x, v x
  let H₂ := ∑ x, v x*(h x)^2
  let H₄ := ∑ x, w x*(h x)^4
  let H := ∑ x, v x*|h x|
  have hv (x : X) : 0 ≤ v x := by dsimp [v]; split <;> first | exact hw x | exact le_rfl
  have hva (x : X) : v x ≤ w x := by dsimp [v]; split <;> first | exact hw x | exact le_rfl
  have hμ : 0 ≤ μ := Finset.sum_nonneg fun x _ => hv x
  have h₂n : 0 ≤ H₂ := Finset.sum_nonneg fun x _ => mul_nonneg (hv x) (sq_nonneg _)
  have h₁ : H^2 ≤ H₂*μ := by
    have hcs := sum_sq_le_sum_mul_sum_of_pointwise Finset.univ v (fun x => |h x|)
      (fun x => (h x)^2) (fun _ => 1) (fun x _ => hv x) (fun _ _ => abs_nonneg _)
      (fun _ _ => sq_nonneg _) (fun _ _ => zero_le_one)
      (fun _ _ => by rw [sq_abs,mul_one])
    simpa only [H,H₂,μ,mul_one] using hcs
  have h₂ : H₂^2 ≤ H₄*μ := by
    have hcs := sum_sq_le_sum_mul_sum_of_pointwise Finset.univ v (fun x => (h x)^2)
      (fun x => (h x)^4) (fun _ => 1) (fun x _ => hv x) (fun _ _ => sq_nonneg _)
      (fun _ _ => by positivity) (fun _ _ => zero_le_one)
      (fun _ _ => by rw [← pow_mul,mul_one])
    simp only [mul_one] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right
      (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hva x) (by positivity)) hμ)
  have habs : |∑ x, v x * h x| ≤ H := by
    exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
      (Finset.sum_congr rfl fun x _ => by rw [abs_mul,abs_of_nonneg (hv x)])
  calc
    _ ≤ H^4 := pow_le_pow_left₀ (abs_nonneg _) habs 4
    _ = (H^2)^2 := by ring
    _ ≤ (H₂*μ)^2 := pow_le_pow_left₀ (sq_nonneg _) h₁ 2
    _ = H₂^2*μ^2 := by ring
    _ ≤ (H₄*μ)*μ^2 := mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)
    _ = _ := by ring

private theorem smoothedTernary_indicator_energy (θ : ℝ)
    (hQ : ∀ (n : ℕ) (f : (Fin n → Fin 3) → ℝ),
      (∑ x, tensorWordMass (ternaryNoiseWeight) x *
        (∑ y, tensorWordNoise (ternaryNoiseKernel θ) x y * f y)^4) ≤
      (∑ x, tensorWordMass (ternaryNoiseWeight) x * (f x)^2)^2)
    {n : ℕ} (A : (Fin n → Fin 3) → Prop) :
    let w := tensorWordMass (n := n) (ternaryNoiseWeight)
    let μ := ∑ x, if A x then w x else 0
    let f (x : Fin n → Fin 3) : ℝ := if A x then 1 else 0
    (∑ x, w x * (∑ y, tensorWordNoise (ternaryNoiseKernel θ) x y * f y)^2) ≤ μ*√μ := by
  dsimp only
  let w := tensorWordMass (n := n) (ternaryNoiseWeight)
  let μ := ∑ x, if A x then w x else 0
  let f (x : Fin n → Fin 3) : ℝ := if A x then 1 else 0
  let T (g : (Fin n → Fin 3) → ℝ) (x : Fin n → Fin 3) :=
    ∑ y, tensorWordNoise (ternaryNoiseKernel θ) x y * g y
  let g := T f
  let E := ∑ x, w x * (g x)^2
  have hw (x : Fin n → Fin 3) : 0 ≤ w x :=
    Finset.prod_nonneg fun i _ => by norm_num [ternaryNoiseWeight]
  have hμ : 0 ≤ μ := Finset.sum_nonneg fun x _ => by split <;> first | exact hw x | exact le_rfl
  have hEq : E = ∑ x, (if A x then w x else 0) * T g x := by
    have hg := ternaryWordNoise_bilinear θ g f
    have hf := ternaryWordNoise_bilinear θ f g
    change (∑ x, w x*g x*g x) = _ at hg
    change (∑ x, w x*f x*T g x) = _ at hf
    calc
      _ = ∑ x, w x*g x*g x := Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ k, θ^ternaryWordDegree k * ternaryWordCoeff g k * ternaryWordCoeff f k := hg
      _ = ∑ x, w x*f x*T g x := by
        rw [hf]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : A x <;> simp [f,hx,w]
  have h := weighted_indicator_fourth w A (T g) hw
  change |∑ x, (if A x then w x else 0) * T g x|^4 ≤ μ^3 * _ at h
  rw [← hEq] at h
  have hE : 0 ≤ E := Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _)
  rw [abs_of_nonneg hE] at h
  have hh : E^4 ≤ μ^3*E^2 := h.trans
    (mul_le_mul_of_nonneg_left (hQ n g) (pow_nonneg hμ _))
  change E ≤ μ*√μ
  by_cases hE0 : E = 0
  · rw [hE0]
    exact mul_nonneg hμ (Real.sqrt_nonneg _)
  · have hE2 : 0 < E^2 := sq_pos_of_pos (lt_of_le_of_ne hE (Ne.symm hE0))
    have h₂ : E^2 ≤ μ^3 := (mul_le_mul_iff_left₀ hE2).mp (by nlinarith only [hh])
    apply le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hμ (Real.sqrt_nonneg _))
    rw [mul_pow,Real.sq_sqrt hμ]
    nlinarith only [h₂]


theorem ternaryWordNoise_coeff (θ : ℝ) {n : ℕ}
    (f : (Fin n → Fin 3) → ℝ) (k : Fin n → Fin 3) :
    ternaryWordCoeff (fun x => ∑ y, tensorWordNoise (ternaryNoiseKernel θ) x y * f y) k =
      θ^ternaryWordDegree k * ternaryWordCoeff f k := by
  classical
  let u := tensorWordMass (n := n) (ternaryNoiseWeight)
  let φ := ternaryWordScore (n := n)
  let c := ternaryWordCoeff f
  unfold ternaryWordCoeff
  simp_rw [ternaryWordNoise_expansion θ f]
  change (∑ x, u x * (∑ j, (θ^ternaryWordDegree j*c j)*φ j x)*φ k x) = _
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ j, (θ^ternaryWordDegree j*c j)*(∑ x, u x*(φ j x*φ k x)) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      simp [u,φ,c,ternaryWordScore_orthogonal]
      rw [← Finset.mul_sum]
      rfl

private theorem ternaryWordNoise_energy (θ : ℝ) {n : ℕ}
    (f : (Fin n → Fin 3) → ℝ) :
    (∑ x, tensorWordMass (ternaryNoiseWeight) x *
      (∑ y, tensorWordNoise (ternaryNoiseKernel θ) x y * f y)^2) =
      ∑ k, (θ^ternaryWordDegree k)^2 * (ternaryWordCoeff f k)^2 := by
  rw [ternaryWordCoeff_parseval]
  simp only [ternaryWordNoise_coeff θ, mul_pow]

/-- Bias-dependent constants for a finite small-set bound at any fixed
positive noise level. The high-degree remainder can be made arbitrarily small. -/
theorem exists_ternary_bucket_bound (θ ell r : ℝ)
    (hθ : 0 < θ) (hθ1 : θ < 1) (hell : 0 ≤ ell) (hell1 : ell < 1) (hr : 0 < r)
    (hsite : ∀ f : Fin 3 → ℝ,
      (∑ x, ternaryNoiseWeight x * (∑ y, ternaryNoiseKernel θ x y * f y)^4) ≤
      (∑ x, ternaryNoiseWeight x * (f x)^2)^2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (A : (Fin n → Fin 3) → Prop),
      let w := tensorWordMass (n := n) (ternaryNoiseWeight)
      let μ := ∑ x, if A x then w x else 0
      (∑ x, ∑ y, if A x ∧ A y then
        w x * tensorWordNoise (ternaryNoiseKernel ell) x y else 0) ≤ C*μ*√μ+r*μ := by
  classical
  have Hθ := tensorWordNoise_quartic ternaryNoiseWeight (ternaryNoiseKernel θ)
    (fun _ => by norm_num [ternaryNoiseWeight]) hsite
  obtain ⟨d,hd⟩ : ∃ d : ℕ, ell^d < r := exists_pow_lt_of_lt_one hr hell1
  let C := ((θ^d)^2)⁻¹
  have hθd : 0 < (θ^d)^2 := sq_pos_of_pos (pow_pos hθ _)
  have hC : 0 < C := inv_pos.mpr hθd
  refine ⟨C,hC,?_⟩
  intro n A
  dsimp only
  let w := tensorWordMass (n := n) (ternaryNoiseWeight)
  let f (x : Fin n → Fin 3) : ℝ := if A x then 1 else 0
  let μ := ∑ x, if A x then w x else 0
  let c := ternaryWordCoeff f
  have hP : (∑ k, (c k)^2) = μ := by
    rw [← ternaryWordCoeff_parseval f]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : A x <;> simp [f,hx,w]
  have hθE := smoothedTernary_indicator_energy θ Hθ A
  dsimp only at hθE
  rw [ternaryWordNoise_energy θ] at hθE
  have hlower (k : Fin n → Fin 3) (hk : ternaryWordDegree k ≤ d) :
      1 ≤ C*(θ^ternaryWordDegree k)^2 := by
    have H := pow_le_pow_of_le_one hθ.le hθ1.le hk
    have hsq := pow_le_pow_left₀ (pow_nonneg hθ.le _) H 2
    exact (show 1 = C*(θ^d)^2 by exact (inv_mul_cancel₀ hθd.ne').symm).le.trans
      (mul_le_mul_of_nonneg_left hsq hC.le)
  have hhigh (k : Fin n → Fin 3) (hk : ¬ ternaryWordDegree k ≤ d) :
      ell^ternaryWordDegree k ≤ r :=
    (pow_le_pow_of_le_one hell hell1.le (by omega : d ≤ ternaryWordDegree k)).trans hd.le
  have hsum : (∑ k, ell^ternaryWordDegree k*(c k)^2) ≤
      C*(∑ k, (θ^ternaryWordDegree k)^2*(c k)^2)+r*(∑ k, (c k)^2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro k _
    by_cases hk : ternaryWordDegree k ≤ d
    · have hg := (pow_le_one₀ hell hell1.le (n := ternaryWordDegree k)).trans (hlower k hk)
      have hb := mul_le_mul_of_nonneg_right hg (sq_nonneg (c k))
      nlinarith [mul_nonneg hr.le (sq_nonneg (c k))]
    · have hb := mul_le_mul_of_nonneg_right (hhigh k hk) (sq_nonneg (c k))
      nlinarith [mul_nonneg hC.le (mul_nonneg (sq_nonneg (θ^ternaryWordDegree k)) (sq_nonneg (c k)))]
  calc
    _ = ∑ x, w x*f x*(∑ y, tensorWordNoise (ternaryNoiseKernel ell) x y*f y) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      by_cases hx : A x <;> by_cases hy : A y <;> simp [f,hx,hy,w]
    _ = ∑ k, ell^ternaryWordDegree k*(c k)^2 := by
      rw [ternaryWordNoise_bilinear ell]
      exact Finset.sum_congr rfl fun _ _ => by dsimp [c]; ring
    _ ≤ _ := hsum.trans (by
      rw [hP]
      exact add_le_add (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hθE hC.le) le_rfl)

end Green17
