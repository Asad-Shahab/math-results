module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

public section
open scoped BigOperators
namespace Green17
namespace VotingBessel

variable {A I : Type*} [Fintype A] [Fintype I]

@[expose] noncomputable def avg (w : A → ℝ) (f : A → ℝ) : ℝ :=
  ∑ a, w a * f a

theorem avg_add (w f g : A → ℝ) :
    avg w (fun a => f a + g a) = avg w f + avg w g := by
  simp only [avg, mul_add, Finset.sum_add_distrib]

theorem avg_sub (w f g : A → ℝ) :
    avg w (fun a => f a - g a) = avg w f - avg w g := by
  simp only [avg, mul_sub, Finset.sum_sub_distrib]

theorem avg_mul_const (w f : A → ℝ) (c : ℝ) :
    avg w (fun a => f a * c) = avg w f * c := by
  simp only [avg, ← mul_assoc, Finset.sum_mul]

theorem avg_const_mul (w f : A → ℝ) (c : ℝ) :
    avg w (fun a => c * f a) = c * avg w f := by
  simpa only [mul_comm c] using avg_mul_const w f c

theorem avg_const (w : A → ℝ) (hw : ∑ a, w a = 1) (c : ℝ) :
    avg w (fun _ => c) = c := by simp [avg, ← Finset.sum_mul, hw]

theorem avg_sum (w : A → ℝ) (f : I → A → ℝ) :
    avg w (fun a => ∑ i, f i a) = ∑ i, avg w (f i) := by
  unfold avg
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

theorem avg_congr (w : A → ℝ) {f g : A → ℝ} (h : ∀ a, f a = g a) :
    avg w f = avg w g := congrArg (avg w) (funext h)

theorem avg_nonneg (w f : A → ℝ) (hw : ∀ a, 0 ≤ w a) (hf : ∀ a, 0 ≤ f a) :
    0 ≤ avg w f := Finset.sum_nonneg fun a _ => mul_nonneg (hw a) (hf a)

/-- Weighted finite Bessel, with orthogonal but not necessarily normalized vectors. -/
theorem weighted_bessel [DecidableEq I] (w g : A → ℝ) (f : I → A → ℝ)
    (v : I → ℝ) (hw : ∀ a, 0 ≤ w a) (hv : ∀ i, 0 < v i)
    (hff : ∀ i j, avg w (fun a => f i a * f j a) = if i = j then v i else 0) :
    (∑ i, (avg w (fun a => g a * f i a))^2 / v i) ≤ avg w (fun a => (g a)^2) := by
  let u (i : I) := avg w (fun a => g a * f i a)
  let c (i : I) := u i / v i
  let P (a : A) := ∑ i, c i * f i a
  have cross : avg w (fun a => g a * P a) = ∑ i, c i * u i := by
    dsimp only [P]
    simp_rw [Finset.mul_sum]
    rw [avg_sum]
    apply Finset.sum_congr rfl
    intro i _
    change avg w (fun a => g a * (c i * f i a)) = _
    simpa only [u, mul_left_comm] using avg_const_mul w (fun a => g a * f i a) (c i)
  have proj : avg w (fun a => (P a)^2) = ∑ i, c i * u i := by
    simp_rw [P, pow_two, Finset.sum_mul_sum]
    rw [avg_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [avg_sum]
    have hsingle (j : I) :
        avg w (fun a => (c i * f i a) * (c j * f j a)) =
          c i * c j * (if i = j then v i else 0) := by
      rw [← hff]
      convert avg_const_mul w (fun a => f i a * f j a) (c i * c j) using 1
      apply avg_congr
      intro a
      ring
    simp_rw [hsingle]
    rw [Finset.sum_eq_single i]
    · simp only [ite_true]
      dsimp [c]
      field_simp [(hv i).ne']
    · intro j _ h
      simp [Ne.symm h]
    · simp
  have resid := avg_nonneg w (fun a => (g a - P a)^2) hw (fun a => sq_nonneg _)
  have hexpand : avg w (fun a => (g a - P a)^2) =
      avg w (fun a => (g a)^2) - 2 * avg w (fun a => g a * P a) +
      avg w (fun a => (P a)^2) := by
    rw [← avg_const_mul, ← avg_sub, ← avg_add]
    apply avg_congr
    intro a
    ring
  rw [hexpand, cross, proj] at resid
  have he : (∑ i, c i * u i) = ∑ i, (u i)^2 / v i := by
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [c]
    rw [div_mul_eq_mul_div, pow_two]
  rw [he] at resid
  exact (by linarith : (∑ i, (u i)^2 / v i) ≤ avg w (fun a => (g a)^2))

@[expose] noncomputable def indicator (P : A → Prop) [DecidablePred P] (a : A) : ℝ :=
  if P a then 1 else 0

@[expose] noncomputable def bit (b : I → A → Bool) (i : I) (a : A) : ℝ :=
  if b i a then 1 else 0

@[expose] noncomputable def condMean (w : A → ℝ) (b : I → A → Bool)
    (E : A → Prop) [DecidablePred E] (i : I) : ℝ :=
  avg w (fun a => indicator E a * bit b i a) / avg w (indicator E)

/-- Algebraic covariance of centered functions. -/
theorem avg_centered_mul (w f g : A → ℝ) (hw : ∑ a, w a = 1) (p q : ℝ) :
    avg w (fun a => (f a - p) * (g a - q)) =
      avg w (fun a => f a * g a) - avg w f * q - p * avg w g + p*q := by
  rw [← avg_const w hw (p*q), ← avg_const_mul, ← avg_mul_const,
    ← avg_sub, ← avg_sub, ← avg_add]
  apply avg_congr
  intro a
  ring

/-- Under pairwise independence of the bits, conditioning on any event of
positive mass has bounded total standardized squared change of the bit means.
The event need not be a function of the bits. -/
theorem conditional_bit_bessel [DecidableEq I] (w : A → ℝ)
    (b : I → A → Bool) (E : A → Prop) [DecidablePred E] (p : I → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hw₁ : ∑ a, w a = 1)
    (hp : ∀ i, 0 < p i ∧ p i < 1)
    (hmean : ∀ i, avg w (bit b i) = p i)
    (hind : ∀ i j, i ≠ j → avg w (fun a => bit b i a * bit b j a) = p i * p j)
    (hd : 0 < avg w (indicator E)) :
    (∑ i, (condMean w b E i - p i)^2 / (p i * (1-p i))) ≤
      1 / avg w (indicator E) - 1 := by
  let d := avg w (indicator E)
  let f (i : I) (a : A) := bit b i a - p i
  let g (a : A) := indicator E a / d - 1
  let v (i : I) := p i * (1-p i)
  have hv (i : I) : 0 < v i := mul_pos (hp i).1 (sub_pos.mpr (hp i).2)
  have hdiag (i : I) :
      avg w (fun a => bit b i a * bit b i a) = p i := by
    rw [← hmean i]
    apply avg_congr
    intro a
    cases hb : b i a <;> simp [bit,hb]
  have hff (i j : I) : avg w (fun a => f i a * f j a) = if i = j then v i else 0 := by
    dsimp only [f]
    rw [avg_centered_mul w _ _ hw₁, hmean, hmean]
    by_cases he : i = j
    · subst j
      rw [hdiag, ite_eq_left rfl]
      dsimp [v]
      ring
    · rw [hind i j he, ite_eq_right he]
      ring
  have hcross (i : I) : avg w (fun a => g a * f i a) = condMean w b E i - p i := by
    change avg w (fun a => (indicator E a / d - 1) * (bit b i a - p i)) = _
    rw [avg_centered_mul w _ _ hw₁, hmean]
    have hh : avg w (fun a => indicator E a / d) = 1 := by
      simp_rw [div_eq_mul_inv]
      rw [avg_mul_const]
      exact mul_inv_cancel₀ hd.ne'
    have hh' : avg w (fun a => indicator E a / d * bit b i a) = condMean w b E i := by
      unfold condMean
      change _ = _ / d
      rw [div_eq_mul_inv, ← avg_mul_const]
      apply avg_congr
      intro a
      ring
    rw [hh, hh']
    ring
  have hE₂ : avg w (fun a => indicator E a * indicator E a) = d := by
    apply avg_congr
    intro a
    by_cases he : E a <;> simp [indicator, he]
  have hg : avg w (fun a => (g a)^2) = 1 / d - 1 := by
    dsimp only [g]
    simp only [pow_two]
    rw [avg_centered_mul w _ _ hw₁]
    have h1 : avg w (fun a => indicator E a / d) = 1 := by
      simp_rw [div_eq_mul_inv]
      rw [avg_mul_const]
      exact mul_inv_cancel₀ hd.ne'
    have h2 : avg w (fun a => indicator E a / d * (indicator E a / d)) = 1 / d := by
      calc
        _ = avg w (fun a => indicator E a * indicator E a) * (d⁻¹ * d⁻¹) := by
          rw [← avg_mul_const]
          apply avg_congr
          intro a
          ring
        _ = 1 / d := by rw [hE₂]; field_simp [hd.ne']
    rw [h1,h2]
    ring
  have h := weighted_bessel w g f v hw hv hff
  simpa only [hcross,hg,v,d] using h


/-- At most 4(1/d−1)/p₀ coordinates fall below p₀/2 after conditioning.
This strengthens the bound 4(1/d−1)/p₀² when 0 < p₀ ≤ 1. -/
theorem card_low_condMean [DecidableEq I] (w : A → ℝ)
    (b : I → A → Bool) (E : A → Prop) [DecidablePred E] (p : I → ℝ)
    (w0 : ∀ a, 0 ≤ w a) (w1 : ∑ a, w a = 1)
    (hp : ∀ i, 0 < p i ∧ p i < 1)
    (hmean : ∀ i, avg w (bit b i) = p i)
    (hind : ∀ i j, i ≠ j → avg w (fun a => bit b i a * bit b j a) = p i * p j)
    (hd : 0 < avg w (indicator E)) (p₀ : ℝ) (h₀ : 0 < p₀)
    (hlow : ∀ i, p₀ ≤ p i) :
    let J : Finset I := Finset.univ.filter (fun i => condMean w b E i < p₀/2)
    (J.card : ℝ) ≤ 4 * (1 / avg w (indicator E) - 1) / p₀ := by
  classical
  dsimp only
  let J : Finset I := Finset.univ.filter (fun i => condMean w b E i < p₀/2)
  let v (i : I) := p i * (1 - p i)
  let u (i : I) := (condMean w b E i - p i)^2 / v i
  have hu : ∀ i, 0 ≤ u i := fun i => div_nonneg (sq_nonneg _)
    (mul_nonneg (hp i).1.le (sub_nonneg.mpr (hp i).2.le))
  have hJ : ∀ i ∈ J, p₀ / 4 ≤ u i := by
    intro i hi
    have he := (Finset.mem_filter.mp hi).2
    have hgap : p i / 2 ≤ p i - condMean w b E i := by linarith [hlow i]
    have hsq : (p i / 2)^2 ≤ (p i - condMean w b E i)^2 :=
      pow_le_pow_left₀ (div_nonneg (hp i).1.le (by positivity)) hgap 2
    calc
      p₀ / 4 ≤ p i / 4 := div_le_div_of_nonneg_right (hlow i) (by positivity)
      _ ≤ u i := by
        apply (le_div_iff₀ (mul_pos (hp i).1 (sub_pos.mpr (hp i).2))).2
        calc
          p i / 4 * v i = (p i / 2)^2 * (1 - p i) := by dsimp [v]; ring
          _ ≤ (p i / 2)^2 := mul_le_of_le_one_right (sq_nonneg _) (by linarith [(hp i).1])
          _ ≤ _ := by linarith
  have hs : (J.card : ℝ) * (p₀ / 4) ≤ ∑ i, u i := by
    calc
      _ = ∑ i ∈ J, p₀ / 4 := by simp [nsmul_eq_mul]
      _ ≤ ∑ i ∈ J, u i := Finset.sum_le_sum hJ
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hu i)
  have hb := conditional_bit_bessel w b E p w0 w1 hp hmean hind hd
  have H := hs.trans hb
  dsimp only [J] at H
  apply (le_div_iff₀ h₀).2
  linarith


theorem avg_mono (w f g : A → ℝ) (hw : ∀ a, 0 ≤ w a) (hfg : ∀ a, f a ≤ g a) :
    avg w f ≤ avg w g := Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hfg a) (hw a)

omit [Fintype I] in
/-- A bit of deterministic mean retains that mean under every event of positive mass. -/
theorem condMean_of_deterministic (w : A → ℝ) (b : I → A → Bool)
    (E : A → Prop) [DecidablePred E] (i : I)
    (hw : ∀ a, 0 ≤ w a) (hw₁ : ∑ a, w a = 1)
    (hd : 0 < avg w (indicator E))
    (hp : avg w (bit b i) = 0 ∨ avg w (bit b i) = 1) :
    condMean w b E i = avg w (bit b i) := by
  let d := avg w (indicator E)
  let q := avg w (fun a => indicator E a * bit b i a)
  have hq₀ : 0 ≤ q := avg_nonneg w _ hw (by
    intro a
    by_cases h : E a <;> cases hb : b i a <;> simp [indicator, bit, h, hb])
  have hq₁ : q ≤ avg w (bit b i) := avg_mono w _ _ hw (by
    intro a
    by_cases h : E a <;> cases hb : b i a <;> simp [indicator, bit, h, hb])
  have hq₂ : q ≤ d := avg_mono w _ _ hw (by
    intro a
    by_cases h : E a <;> cases hb : b i a <;> simp [indicator, bit, h, hb])
  have hq₃ : d - q ≤ 1 - avg w (bit b i) := by
    change avg w (indicator E) - q ≤ _
    rw [← avg_const w hw₁ 1, ← avg_sub]
    rw [← avg_sub]
    exact avg_mono w _ _ hw (by
      intro a
      by_cases h : E a <;> cases hb : b i a <;> simp [indicator, bit, h, hb])
  change q / d = _
  rcases hp with hp|hp
  · rw [hp] at hq₁ ⊢
    rw [le_antisymm hq₁ hq₀, zero_div]
  · rw [hp,sub_self] at hq₃
    rw [hp, le_antisymm hq₂ (sub_nonpos.mp hq₃), div_self hd.ne']

#print axioms condMean_of_deterministic
#print axioms weighted_bessel
#print axioms conditional_bit_bessel
#print axioms card_low_condMean

end VotingBessel
end Green17

