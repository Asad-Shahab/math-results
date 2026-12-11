module
public import Green17.FiniteFactorEnergy

/-! Quantitative refinement forced by a bounded finite witness. -/
public section
open scoped BigOperators
namespace Green17
namespace FiniteFactorEnergy
open Classical

theorem residual_orthogonal_complex {X Z : Type*} [Fintype X] [Fintype Z]
    (w f : X → ℝ) (b : X → Z) (v : Z → ℂ) (hw : ∀ x, 0 ≤ w x) :
    finiteWeightedInner w (fun x => ((f x-cellMean w f b (b x) : ℝ) : ℂ)) (fun x => v (b x)) = 0 := by
  have hre := residual_orthogonal w f b (fun z => (v z).re) hw
  have him := residual_orthogonal w f b (fun z => (v z).im) hw
  apply Complex.ext
  · simpa [finiteWeightedInner, Complex.re_sum, Complex.re_ofReal_mul, Complex.conj_re,mul_assoc]
      using hre
  · have H : ∑ x, -(w x * (f x-cellMean w f b (b x)) * (v (b x)).im) = 0 := by
      rw [Finset.sum_neg_distrib,him,neg_zero]
    simpa [finiteWeightedInner, Complex.im_sum, Complex.im_ofReal_mul, Complex.conj_im,mul_neg,mul_assoc]
      using H

/-- A refined finite factor whose bounded-energy test correlates with the old
residual gains at least η²/M in squared conditional-mean energy. -/
theorem refine_energy_gain {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (w f : X → ℝ) (a : X → Y) (b : X → Z) (forget : Z → Y)
    (hsub : ∀ x, forget (b x) = a x) (hw : ∀ x, 0 ≤ w x) (v : Z → ℂ)
    (η M : ℝ) (hη : 0 ≤ η) (hM : 0 < M)
    (hV : ∑ x, w x * ‖v (b x)‖^2 ≤ M)
    (hcor : η ≤ ‖finiteWeightedInner w (fun x => ((f x-cellMean w f a (a x) : ℝ) : ℂ))
      (fun x => v (b x))‖) :
    (∑ x, w x * (cellMean w f a (a x))^2) + η^2/M ≤
      ∑ x, w x * (cellMean w f b (b x))^2 := by
  let R (x : X) : ℂ := ((cellMean w f b (b x)-cellMean w f a (a x) : ℝ) : ℂ)
  let V (x : X) := v (b x)
  have hR : finiteWeightedInner w (fun x => ((f x-cellMean w f a (a x) : ℝ):ℂ)) V =
      finiteWeightedInner w R V := by
    have H := residual_orthogonal_complex w f b v hw
    have he : finiteWeightedInner w (fun x => ((f x-cellMean w f a (a x) : ℝ):ℂ)) V =
        finiteWeightedInner w (fun x => ((f x-cellMean w f b (b x) : ℝ):ℂ)) V +
          finiteWeightedInner w R V := by
      unfold finiteWeightedInner
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      simp only [R,Complex.ofReal_sub]
      ring
    rw [he,H,zero_add]
  rw [hR] at hcor
  let E := ∑ x, w x * ‖R x‖^2
  have he : 0 ≤ E := Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _)
  have HC := finiteWeightedInner_norm_sq_le_weightedSq w R V hw
  have HH := (pow_le_pow_left₀ hη hcor 2).trans (HC.trans (mul_le_mul_of_nonneg_left hV he))
  have Hη : η^2/M ≤ E := (div_le_iff₀ hM).2 HH
  have hE : E = ∑ x, w x * (cellMean w f b (b x)-cellMean w f a (a x))^2 := by
    unfold E R
    simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [refine_energy w f a b forget hsub hw]
  exact add_le_add_right (Hη.trans_eq hE) _

#print axioms refine_energy_gain
end FiniteFactorEnergy
end Green17
