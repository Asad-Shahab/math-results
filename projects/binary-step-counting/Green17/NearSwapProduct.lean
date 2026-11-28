module
public import Green17.SchmidtOverlap
public import Green17.SwapReindex

/-! The near-maximal swap inverse for a genuine finite product test. -/
public section
open scoped BigOperators
namespace Green17

@[expose] noncomputable def wordProductTest {I S : Type*} [Fintype I]
    (p : I → S → ℂ) (z : I → S) : ℂ :=
  ∏ i, p i (z i)

@[expose] def unitCoordinateFactors {I S : Type*} [Fintype S]
    (w : I → S → ℝ) (p : I → S → ℂ) : Prop :=
  ∀ i, ∑ s, w i s * ‖p i s‖ ^ 2 = 1

@[expose] def hasWordProductOverlap {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (r : ℝ) : Prop :=
  ∃ p : I → S → ℂ, unitCoordinateFactors w p ∧
    r ≤ ‖finiteWeightedInner (fun z : I → S => ∏ i, w i (z i)) f (wordProductTest p)‖

theorem hasWordProductOverlap_mono {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) {a b : ℝ} (hab : a ≤ b) :
    hasWordProductOverlap w f b → hasWordProductOverlap w f a := by
  rintro ⟨p,hp,hb⟩
  exact ⟨p,hp,hab.trans hb⟩

theorem wordProductTest_sum {I J S : Type*} [Fintype I] [Fintype J]
    (p : I → S → ℂ) (q : J → S → ℂ) (z : I ⊕ J → S) :
    wordProductTest (Sum.elim p q) z =
      wordProductTest p (fun i => z (Sum.inl i)) * wordProductTest q (fun j => z (Sum.inr j)) := by
  unfold wordProductTest
  rw [Fintype.prod_sum_type]
  rfl

theorem singleton_word_factors {I S : Type*} [Fintype I] [DecidableEq I] [Unique I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (hn : wordL2Energy w f = 1) :
    ∃ p : I → S → ℂ, unitCoordinateFactors w p ∧ wordProductTest p = f := by
  let p : I → S → ℂ := fun _ s => f (fun _ => s)
  have he (z : I → S) : (fun _ : I => z default) = z := by
    funext i
    rw [Unique.eq_default i]
  have hsum : wordL2Energy w f = ∑ s, w default s * ‖f (fun _ => s)‖ ^ 2 := by
    unfold wordL2Energy
    apply Fintype.sum_equiv (Equiv.funUnique I S)
    intro z
    rw [Fintype.prod_unique]
    change w default (z default) * ‖f z‖ ^ 2 = w default (z default) * ‖f (fun _ => z default)‖ ^ 2
    rw [he]
  refine ⟨p,?_,?_⟩
  · intro i
    rw [Unique.eq_default i]
    exact hsum.symm.trans hn
  · funext z
    unfold wordProductTest
    rw [Fintype.prod_unique]
    exact congrArg f (he z)

/-- Induction from the right block to the union with a singleton block. -/
theorem high_swap_product_overlap_sum {I J S : Type*} [Fintype I] [Fintype J] [Fintype S]
    [DecidableEq I] [DecidableEq J] [Unique I]
    (w : I ⊕ J → S → ℝ) (f : (I ⊕ J → S) → ℂ) (hw : ∀ i x, 0 < w i x)
    (hn : wordL2Energy w f = 1) (hnear : (19:ℝ)/20 ≤ wordSwapEnergy w f f)
    (ih : ∀ b : (J → S) → ℂ, wordL2Energy (fun j => w (Sum.inr j)) b = 1 →
      (19:ℝ)/20 ≤ wordSwapEnergy (fun j => w (Sum.inr j)) b b →
      hasWordProductOverlap (fun j => w (Sum.inr j)) b
        (1-2*(1-wordSwapEnergy (fun j => w (Sum.inr j)) b b))) :
    hasWordProductOverlap w f (1-2*(1-wordSwapEnergy w f f)) := by
  obtain ⟨c,a,b,hc,ha,hb,hc₂,hc₁,hgain,hoverlap⟩ := high_swap_leading_overlap w f hw hn hnear
  have hbnear : (19:ℝ)/20 ≤ wordSwapEnergy (fun j => w (Sum.inr j)) b b := by linarith
  obtain ⟨q,hq,hQ⟩ := ih b hb hbnear
  obtain ⟨p,hp,hP⟩ := singleton_word_factors (fun i => w (Sum.inl i)) a ha
  refine ⟨Sum.elim p q,?_,?_⟩
  · intro i
    cases i with
    | inl i => exact hp i
    | inr i => exact hq i
  · have H : wordProductTest (Sum.elim p q) = fun z =>
        a (fun i => z (Sum.inl i)) * wordProductTest q (fun j => z (Sum.inr j)) := by
      funext z
      rw [wordProductTest_sum, hP]
    rw [H, hoverlap, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc.le]
    apply near_swap_overlap_induction_step (show 1-wordSwapEnergy w f f ≤ 1/20 by linarith)
      hc.le hc₁ hc₂
    linarith


/-- Product overlap is preserved by a bijection of the coordinates. -/
theorem hasWordProductOverlap_reindex {I J S : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype S]
    (e : I ≃ J) (w : I → S → ℝ) (f : (I → S) → ℂ) (r : ℝ)
    (h : hasWordProductOverlap w f r) :
    hasWordProductOverlap (fun j => w (e.symm j)) (fun y => f ((wordReindex e).symm y)) r := by
  obtain ⟨p,hp,hr⟩ := h
  refine ⟨fun j => p (e.symm j),fun j => hp (e.symm j),?_⟩
  have hP : wordProductTest (fun j => p (e.symm j)) =
      fun y => wordProductTest p ((wordReindex e).symm y) := by
    funext y
    have H := wordReindex_prod e p ((wordReindex e).symm y)
    simpa only [wordProductTest, Equiv.apply_symm_apply] using H
  rw [hP, finiteWeightedInner_wordReindex]
  exact hr

/-- Unit-normalized near-maximal finite swap gives a normalized product
overlap at least `1-2(1-swap)` in every finite dimension. -/
theorem nearMaximalSwap_inverse_unit {S : Type*} [Fintype S] (n : ℕ)
    (w : Fin n → S → ℝ) (f : (Fin n → S) → ℂ) (hw : ∀ i x, 0 < w i x)
    (hn : wordL2Energy w f = 1) (hnear : (19:ℝ)/20 ≤ wordSwapEnergy w f f) :
    hasWordProductOverlap w f (1-2*(1-wordSwapEnergy w f f)) := by
  induction n with
  | zero =>
      let _ : Unique (Fin 0 → S) := ⟨⟨fun i => Fin.elim0 i⟩, fun x => funext fun i => Fin.elim0 i⟩
      let x₀ : Fin 0 → S := default
      have H : ‖f x₀‖ ^ 2 = 1 := by
        simpa only [wordL2Energy, Fintype.sum_unique, Fintype.prod_empty, one_mul] using hn
      have H' : ‖f x₀‖ = 1 := by
        nlinarith [norm_nonneg (f x₀)]
      have hE : wordSwapEnergy w f f ≤ 1 := by
        have hh := wordSwapEnergy_le_norm_products w f f (fun i a => (hw i a).le)
        change wordSwapEnergy w f f ≤ wordL2Energy w f * wordL2Energy w f at hh
        simpa only [hn, mul_one] using hh
      refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i,?_⟩
      simp only [finiteWeightedInner, Fintype.sum_unique, Fintype.prod_empty,
        wordProductTest, Complex.ofReal_one, star_one, mul_one, one_mul]
      change 1-2*(1-wordSwapEnergy w f f) ≤ ‖f x₀‖
      rw [H']
      linarith
  | succ n ih =>
      let e := finOneSumSucc n
      let v (i : Fin 1 ⊕ Fin n) := w (e i)
      let F (x : Fin 1 ⊕ Fin n → S) := f (wordReindex e x)
      have hRI (x : (Fin 1 ⊕ Fin n) → S) : (wordReindex e.symm).symm x = wordReindex e x := by
        funext i
        rfl
      have hL : wordL2Energy v F = wordL2Energy w f := by
        simpa only [v, F, hRI, Equiv.symm_symm] using (wordL2Energy_reindex e.symm w f)
      have hE : wordSwapEnergy v F F = wordSwapEnergy w f f := by
        simpa only [v, F, hRI, Equiv.symm_symm] using (wordSwapEnergy_reindex e.symm w f f)
      have H := high_swap_product_overlap_sum v F (fun i x => hw (e i) x)
        (hL.trans hn) (hE.symm ▸ hnear)
        (fun b hb hnear' => ih (fun j => v (Sum.inr j)) b
          (fun j x => hw (e (Sum.inr j)) x) hb hnear')
      rw [hE] at H
      have HH := hasWordProductOverlap_reindex e v F _ H
      have hback (x : Fin (n+1) → S) : F ((wordReindex e).symm x) = f x := by
        simp only [F, Equiv.apply_symm_apply]
      simpa only [v, hback, Equiv.apply_symm_apply] using HH

end Green17
