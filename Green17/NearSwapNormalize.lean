module
public import Green17.NearSwapProduct

/-! Remove the unit normalization from the near-maximal swap inverse. -/
public section
open scoped BigOperators
namespace Green17

theorem wordL2Energy_scale {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (c : ℝ) :
    wordL2Energy w (fun x => (c : ℂ) * f x) = c^2 * wordL2Energy w f := by
  unfold wordL2Energy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

theorem wordSwapEnergy_scale {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (c : ℝ) :
    wordSwapEnergy w (fun x => (c : ℂ) * f x) (fun x => (c : ℂ) * f x) =
      c^4 * wordSwapEnergy w f f := by
  rw [wordSwapEnergy_eq_gram_sq, wordSwapEnergy_eq_gram_sq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  have hs :
      swapAverage (fun q => ((c : ℂ) * f q.1) * ((c : ℂ) * f q.2)) p =
        (c : ℂ)^2 * swapAverage (fun q => f q.1 * f q.2) p := by
    have hp (q : (I → S) × (I → S)) : ((c : ℂ) * f q.1) * ((c : ℂ) * f q.2) =
        (c : ℂ)^2 * (f q.1 * f q.2) := by ring
    unfold swapAverage
    simp_rw [hp]
    rw [← Finset.mul_sum]
    ring
  rw [hs]
  simp only [norm_mul, mul_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, ← pow_mul]
  rw [show |c| ^ (2*2) = c^4 by calc
    _ = (|c| ^ 2)^2 := by rw [pow_mul]
    _ = _ := by rw [sq_abs, ← pow_mul]]
  ring

theorem finiteWeightedInner_scale_left {A : Type*} [Fintype A]
    (w : A → ℝ) (f g : A → ℂ) (c : ℂ) :
    finiteWeightedInner w (fun x => c*f x) g = c*finiteWeightedInner w f g := by
  unfold finiteWeightedInner
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- Explicit scale-back inequality for near-unit quartic energy. -/
theorem near_swap_scaleback {e q : ℝ} (he : 0 < e) (he₁ : e ≤ 1)
    (hq : (19:ℝ)/20 ≤ q) :
    1-2*(1-q) ≤ √e * (1-2*(1-q/e^2)) := by
  have hsq := Real.sq_sqrt he.le
  have hs : e ≤ √e := by
    have hx : √e ≤ 1 := (Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using he₁⟩)
    nlinarith [mul_nonneg (Real.sqrt_nonneg e) (sub_nonneg.mpr hx)]
  have hq0 : 0 ≤ q := by linarith
  have hE : e^2 ≤ 1 := by nlinarith
  have hq' : q ≤ q/e^2 := by
    have hp : 0 < e^2 := sq_pos_of_pos he
    apply (le_div_iff₀ hp).2
    simpa using mul_le_mul_of_nonneg_left hE hq0
  have hcut : 0 ≤ 1-2*(1-q/e^2) := by linarith
  have hmul : q ≤ q/e := by
    apply (le_div_iff₀ he).2
    simpa using mul_le_mul_of_nonneg_left he₁ hq0
  calc
    _ ≤ 2*(q/e)-e := by linarith
    _ = e*(1-2*(1-q/e^2)) := by field_simp [he.ne']; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs hcut

set_option maxHeartbeats 600000 in
/-- Near-maximal swap inverse, with no unit-normalization assumption. -/
theorem nearMaximalSwap_inverse {S : Type*} [Fintype S] (n : ℕ)
    (w : Fin n → S → ℝ) (f : (Fin n → S) → ℂ) (hw : ∀ i x, 0 < w i x)
    (hn : wordL2Energy w f ≤ 1) (hnear : (19:ℝ)/20 ≤ wordSwapEnergy w f f) :
    hasWordProductOverlap w f (1-2*(1-wordSwapEnergy w f f)) := by
  let e := wordL2Energy w f
  let q := wordSwapEnergy w f f
  have hE : q ≤ e^2 := by
    simpa only [pow_two, e, q, wordL2Energy] using
      wordSwapEnergy_le_norm_products w f f (fun i a => (hw i a).le)
  have he₀ : 0 ≤ e := Finset.sum_nonneg fun x _ =>
    mul_nonneg (Finset.prod_nonneg fun i _ => (hw i _).le) (sq_nonneg _)
  have he : 0 < e := by
    rcases he₀.eq_or_lt with hzero | hpos
    · have h := hE
      rw [← hzero] at h
      change (19:ℝ)/20 ≤ q at hnear
      linarith
    · exact hpos
  let c := √e
  let F (x : Fin n → S) := ((c⁻¹ : ℝ) : ℂ) * f x
  have hc : 0 < c := Real.sqrt_pos.mpr he
  have hcq : c^2 = e := Real.sq_sqrt he.le
  have hF : F = fun x => ((c⁻¹ : ℝ) : ℂ) * f x := by funext x; simp [F]
  have hunit : wordL2Energy w F = 1 := by
    rw [hF, wordL2Energy_scale, inv_pow, hcq]
    change e⁻¹ * e = 1
    exact inv_mul_cancel₀ he.ne'
  have hswap : wordSwapEnergy w F F = q/e^2 := by
    rw [hF, wordSwapEnergy_scale, inv_pow]
    have h : c^4 = e^2 := by rw [show 4 = 2*2 by decide, pow_mul, hcq]
    rw [h]
    change (e^2)⁻¹*q = q/e^2
    ring
  have hnear' : (19:ℝ)/20 ≤ wordSwapEnergy w F F := by
    rw [hswap]
    apply (le_div_iff₀ (sq_pos_of_pos he)).2
    calc
      _ ≤ (19:ℝ)/20 * 1 := mul_le_mul_of_nonneg_left (by nlinarith) (by norm_num)
      _ ≤ q := by simpa [q] using hnear
  obtain ⟨p,hp,hp'⟩ := nearMaximalSwap_inverse_unit n w F hw hunit hnear'
  refine ⟨p,hp,?_⟩
  have hrec : f = fun x => (c:ℂ) * F x := by
    funext x
    rw [hF]
    push_cast
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    field_simp
  have hinner : finiteWeightedInner (fun z : Fin n → S => ∏ i, w i (z i)) f (wordProductTest p) =
      (c:ℂ) * finiteWeightedInner (fun z : Fin n → S => ∏ i, w i (z i)) F (wordProductTest p) :=
    (congrArg (fun G => finiteWeightedInner (fun z : Fin n → S => ∏ i, w i (z i)) G (wordProductTest p)) hrec).trans
      (finiteWeightedInner_scale_left _ F _ c)
  rw [hinner, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc.le]
  rw [hswap] at hp'
  exact (near_swap_scaleback he hn hnear).trans (mul_le_mul_of_nonneg_left hp' hc.le)

end Green17
