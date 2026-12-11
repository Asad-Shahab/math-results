module
public import Green17.RectSchmidt
public import Green17.WordRestrictionPotential

/-! A high box mask admits a normalized rank-one peel with a checked energy gain. -/
public section
open scoped BigOperators
namespace Green17

theorem wordL2Energy_mask_rectangle {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (m : Finset I) (w : I → S → ℝ) (f : (I → S) → ℂ) :
    wordL2Energy w f =
      rectL2Energy (outsideWeight m w) (maskWeight m w) (Function.swap (splitFn m f)) := by
  unfold wordL2Energy rectL2Energy
  let e := (maskWords (S := S) m).trans (Equiv.prodComm _ _)
  rw [← Fintype.sum_prod_type (fun p : ({i : I // i ∉ m} → S) × (↥m → S) =>
    outsideWeight m w p.1 * maskWeight m w p.2 * ‖splitFn m f p.2 p.1‖ ^ 2)]
  apply Fintype.sum_equiv e
  intro x
  dsimp only [e, Equiv.trans_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  simp only [splitFn, Prod.mk.eta, Equiv.symm_apply_apply]
  rw [mul_comm (outsideWeight m w _)]
  exact congrArg (fun r : ℝ => r * ‖f x‖^2) (maskWords_product_weight m w x).symm

theorem maskEnergy_le_wordL2_sq {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (m : Finset I) (w : I → S → ℝ) (f : (I → S) → ℂ) (hw : ∀ i a, 0 < w i a) :
    maskEnergy m w f f ≤ wordL2Energy w f ^ 2 := by
  rw [wordL2Energy_mask_rectangle m]
  exact rectEnergy_le_L2_sq_of_positive_weights _ _
    (fun _ => Finset.prod_pos fun i _ => hw i.1 _)
    (fun _ => Finset.prod_pos fun i _ => hw i.1 _) _

/-- Uniform masks of box energy at least half the swap average have explicit
positive mass. No dimension-dependent constants occur. -/
theorem high_mask_mass {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (hw : ∀ i a, 0 < w i a)
    (he : 0 < wordL2Energy w f) :
    let p : ℝ := (Fintype.card (Finset I) : ℝ)⁻¹
    wordSwapEnergy w f f / (2 * wordL2Energy w f ^ 2) ≤
      ∑ m : Finset I, if wordSwapEnergy w f f / 2 ≤ maskEnergy m w f f then p else 0 := by
  classical
  dsimp only
  let p : ℝ := (Fintype.card (Finset I) : ℝ)⁻¹
  have hp₀ : 0 ≤ p := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hcard : (Fintype.card (Finset I) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Finset I) ≠ 0)
  have hsum : (∑ _ : Finset I, p) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, p, mul_inv_cancel₀ hcard]
  let q := wordSwapEnergy w f f
  have hmean : q / 2 + q / 2 ≤ ∑ m : Finset I, p * maskEnergy m w f f := by
    have H : (∑ m : Finset I, p * maskEnergy m w f f) = q := by
      rw [← Finset.mul_sum]
      unfold q wordSwapEnergy p
      ring
    rw [H]
    linarith
  have h := finite_mass_ge_of_mean_ge (fun _ : Finset I => p) (fun m => maskEnergy m w f f)
    (fun _ => hp₀) hsum
    (div_nonneg (wordSwapEnergy_nonneg w f f (fun i a => (hw i a).le)) (by norm_num))
    (sq_pos_of_pos he) (fun m => maskEnergy_le_wordL2_sq m w f hw) hmean
  have harith : q/2/(wordL2Energy w f ^ 2) = q/(2*wordL2Energy w f ^ 2) := by ring
  rw [← harith]
  exact h


/-- Peel a rank-one component of a word function across a fixed mask. -/
theorem fixed_mask_schmidt_peel {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (m : Finset I) (w : I → S → ℝ) (f : (I → S) → ℂ) (hw : ∀ i a, 0 < w i a)
    (he : 0 < wordL2Energy w f) :
    ∃ (c : ℝ) (a : ({i : I // i ∉ m} → S) → ℂ) (b : (↥m → S) → ℂ),
      0 < c ∧ maskEnergy m w f f / wordL2Energy w f ≤ c^2 ∧
      wordL2Energy w (fun x => f x - (c:ℂ) * (a (maskWords m x).2 * b (maskWords m x).1)) =
        wordL2Energy w f - c^2 := by
  let u := outsideWeight m w
  let v := maskWeight m w
  let F := Function.swap (splitFn m f)
  have hs : wordL2Energy w f = rectL2Energy u v F := wordL2Energy_mask_rectangle m w f
  obtain ⟨c,a,b,hc,ha,hb,hc',he'⟩ := rectSchmidt_peel u v
    (fun _ => Finset.prod_pos fun i _ => hw i.1 _) (fun _ => Finset.prod_pos fun i _ => hw i.1 _)
    F (hs ▸ he)
  refine ⟨c,a,b,hc,?_,?_⟩
  · rw [hs]
    exact hc'
  · let G (x : I → S) := f x - (c:ℂ) * (a (maskWords m x).2 * b (maskWords m x).1)
    change wordL2Energy w G = _
    rw [wordL2Energy_mask_rectangle m w G, hs]
    have H : Function.swap (splitFn m G) = fun x y => F x y - (c:ℂ) * (a x * b y) := by
      funext x y
      simp only [Function.swap, splitFn, G,F,Equiv.apply_symm_apply]
    rw [H]
    exact he'

/-- Any mask from the high-box event peels a component of the
quantitative size used by the swap inverse iteration. -/
theorem high_mask_quantitative_peel {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (m : Finset I) (w : I → S → ℝ) (f : (I → S) → ℂ) (hw : ∀ i a, 0 < w i a)
    (he : 0 < wordL2Energy w f) (hm : wordSwapEnergy w f f / 2 ≤ maskEnergy m w f f) :
    ∃ (c : ℝ) (a : ({i : I // i ∉ m} → S) → ℂ) (b : (↥m → S) → ℂ),
      0 < c ∧ wordSwapEnergy w f f / (2*wordL2Energy w f) ≤ c^2 ∧
      wordL2Energy w (fun x => f x - (c:ℂ) * (a (maskWords m x).2 * b (maskWords m x).1)) =
        wordL2Energy w f - c^2 := by
  obtain ⟨c,a,b,hc,hc',hr⟩ := fixed_mask_schmidt_peel m w f hw he
  refine ⟨c,a,b,hc,?_,hr⟩
  rw [← div_div]
  exact (div_le_div_of_nonneg_right hm he.le).trans hc'

end Green17
