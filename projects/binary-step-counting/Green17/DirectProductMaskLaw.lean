module
public import Green17.BiasedBitNoise
public import Green17.BernoulliOverlapMonotone

/-! Exact forward and reverse laws of the shared mask in the direct-product test. -/
public section
open scoped BigOperators
namespace Green17

/-- Retention outside the common mask, preserving endpoint marginal p. -/
@[expose] noncomputable def directMaskOutside (p s : ℝ) : ℝ := (p-s)/(1-s)

/-- Resampling correlation between the two endpoint masks. -/
@[expose] noncomputable def directMaskNoise (p s : ℝ) : ℝ := s*(1-p)/(p*(1-s))

/-- Probability an endpoint intersection coordinate belongs to the common mask. -/
@[expose] noncomputable def directMaskReverseRetain (p s : ℝ) : ℝ :=
  s/(s+(1-s)*(directMaskOutside p s)^2)

@[expose] noncomputable def directMaskForward (p s : ℝ) (c a b : Bool) : ℝ :=
  bernoulliBitMass s c *
    (if c then (if a && b then 1 else 0)
      else bernoulliBitMass (directMaskOutside p s) a * bernoulliBitMass (directMaskOutside p s) b)

@[expose] noncomputable def directMaskReverse (p s : ℝ) (a b c : Bool) : ℝ :=
  bernoulliBitMass (if a && b then directMaskReverseRetain p s else 0) c

theorem directMaskOutside_mem (p s : ℝ) (_hs : 0 < s) (hsp : s < p) (hp1 : p < 1) :
    0 < directMaskOutside p s ∧ directMaskOutside p s < 1 := by
  unfold directMaskOutside
  have hden : 0 < 1-s := sub_pos.mpr (hsp.trans hp1)
  exact ⟨div_pos (sub_pos.mpr hsp) hden, (div_lt_one hden).mpr (by linarith)⟩

theorem directMaskNoise_mem (p s : ℝ) (hs : 0 < s) (hsp : s < p) (hp1 : p < 1) :
    0 < directMaskNoise p s ∧ directMaskNoise p s < 1 := by
  unfold directMaskNoise
  have hden : 0 < p*(1-s) := mul_pos (hs.trans hsp) (sub_pos.mpr (hsp.trans hp1))
  refine ⟨div_pos (mul_pos hs (sub_pos.mpr hp1)) hden, (div_lt_one hden).mpr ?_⟩
  nlinarith

theorem directMaskReverseRetain_mem (p s : ℝ) (hs : 0 < s) (hsp : s < p)
    (hp1 : p < 1) : 0 < directMaskReverseRetain p s ∧ directMaskReverseRetain p s < 1 := by
  unfold directMaskReverseRetain
  have hpos := mul_pos (sub_pos.mpr (hsp.trans hp1))
    (sq_pos_of_pos (directMaskOutside_mem p s hs hsp hp1).1)
  have hden : 0 < s+(1-s)*(directMaskOutside p s)^2 := add_pos hs hpos
  exact ⟨div_pos hs hden, (div_lt_one hden).mpr (by linarith)⟩

/-- After marginalizing the common bit, the pair is a stationary biased
resampling pair with an explicit correlation parameter. -/
theorem directMaskEndpointLaw (p s : ℝ) (hs : 0 < s) (hsp : s < p) (hp1 : p < 1)
    (a b : Bool) :
    (∑ c : Bool, directMaskForward p s c a b) =
      bernoulliBitMass p a * bitNoiseKernel p (directMaskNoise p s) a b := by
  have hp : p ≠ 0 := (hs.trans hsp).ne'
  have hs1 : 1-s ≠ 0 := (sub_pos.mpr (hsp.trans hp1)).ne'
  cases a <;> cases b <;>
    simp [directMaskForward,bitNoiseKernel,directMaskOutside,directMaskNoise,bernoulliBitMass] <;>
    field_simp [hp,hs1] <;> ring

/-- Bayes factorization without any division by a zero-mass endpoint atom. -/
theorem directMaskBayesLaw (p s : ℝ) (hs : 0 < s) (hsp : s < p) (hp1 : p < 1)
    (a b c : Bool) :
    directMaskForward p s c a b =
      (bernoulliBitMass p a * bitNoiseKernel p (directMaskNoise p s) a b) *
        directMaskReverse p s a b c := by
  rw [← directMaskEndpointLaw p s hs hsp hp1 a b]
  have hden : 0 < s+(1-s)*(directMaskOutside p s)^2 :=
    add_pos_of_pos_of_nonneg hs (mul_nonneg (sub_nonneg.mpr (hsp.trans hp1).le) (sq_nonneg _))
  cases a <;> cases b <;> cases c <;>
    simp [directMaskForward,directMaskReverse,bernoulliBitMass,directMaskReverseRetain] <;>
    field_simp [pow_two, show s+(1-s)*(directMaskOutside p s)*(directMaskOutside p s) ≠ 0 by
      convert hden.ne' using 2; ring] ; ring

/-- Exact tensor endpoint law for any finite coordinate set. -/
theorem directMaskEndpointWordLaw {I : Type*} [Fintype I] [DecidableEq I]
    (p s : ℝ) (hs : 0 < s) (hsp : s < p) (hp1 : p < 1) (a b : I → Bool) :
    (∑ c : I → Bool, ∏ i, directMaskForward p s (c i) (a i) (b i)) =
      (∏ i, bernoulliBitMass p (a i)) * ∏ i, bitNoiseKernel p (directMaskNoise p s) (a i) (b i) := by
  rw [← Fintype.prod_sum (fun i c => directMaskForward p s c (a i) (b i))]
  simp only [directMaskEndpointLaw p s hs hsp hp1,Finset.prod_mul_distrib]

/-- Conditional on the two endpoint masks, the common mask is an
independent Bernoulli thinning of their intersection. -/
theorem directMaskBayesWordLaw {I : Type*} [Fintype I]
    (p s : ℝ) (hs : 0 < s) (hsp : s < p) (hp1 : p < 1) (a b c : I → Bool) :
    (∏ i, directMaskForward p s (c i) (a i) (b i)) =
      ((∏ i, bernoulliBitMass p (a i)) * ∏ i, bitNoiseKernel p (directMaskNoise p s) (a i) (b i)) *
        ∏ i, directMaskReverse p s (a i) (b i) (c i) := by
  simp only [directMaskBayesLaw p s hs hsp hp1,Finset.prod_mul_distrib]


theorem directMaskReverse_total (p s : ℝ) (a b : Bool) :
    (∑ c : Bool, directMaskReverse p s a b c) = 1 := by
  simp [directMaskReverse,bernoulliBitMass]

theorem directMaskReverse_word_total {I : Type*} [Fintype I] [DecidableEq I]
    (p s : ℝ) (a b : I → Bool) :
    (∑ c : I → Bool, ∏ i, directMaskReverse p s (a i) (b i) (c i)) = 1 := by
  rw [← Fintype.prod_sum (fun i c => directMaskReverse p s (a i) (b i) c)]
  simp only [directMaskReverse_total,Finset.prod_const_one]

theorem directMaskReverse_forced_off (p s : ℝ) {a b : Bool} (h : (a && b) = false) :
    directMaskReverse p s a b true = 0 ∧ directMaskReverse p s a b false = 1 := by
  simp [directMaskReverse,bernoulliBitMass,h]

theorem bitNoiseKernel_total (p ell : ℝ) (a : Bool) :
    ∑ b : Bool, bitNoiseKernel p ell a b = 1 := by
  cases a <;> simp [bitNoiseKernel,bernoulliBitMass] <;> ring

theorem bitNoiseKernel_stationary (p ell : ℝ) (b : Bool) :
    (∑ a : Bool, bernoulliBitMass p a * bitNoiseKernel p ell a b) = bernoulliBitMass p b := by
  cases b <;> simp [bitNoiseKernel,bernoulliBitMass] <;> ring

end Green17
