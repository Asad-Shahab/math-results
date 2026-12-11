module
public import Green17.TernaryUnitPhaseWitness
public import Green17.RestrictionPotential

/-! A unit product correlation persists on many frozen sections. -/
public section
open scoped BigOperators
namespace Green17
open Classical

/-- The correlation of a section with the restriction of the original
coordinate factors to the retained mask. -/
@[expose] noncomputable def phaseFreezeScore {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (m : Finset I) (w : I → S → ℝ) (f : (I → S) → ℂ) (P : I → S → ℂ)
    (a : {i : I // i ∉ m} → S) : ℝ :=
  ‖finiteWeightedInner (maskWeight m w) (freezeOutside m f a)
    (wordProductTest (fun i : ↥m => P i.val))‖

theorem phaseFreezeScore_sum_ge_overlap {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (m : Finset I) (w : I → S → ℝ) (f : (I → S) → ℂ) (P : I → S → ℂ)
    (hw : ∀ i a, 0 ≤ w i a) (hP : ∀ i a, ‖P i a‖ = 1) :
    ‖finiteWeightedInner (fun x : I → S => ∏ i, w i (x i)) f (wordProductTest P)‖ ≤
       ∑ a : {i : I // i ∉ m} → S, outsideWeight m w a * phaseFreezeScore m w f P a := by
  let A := {i : I // i ∉ m} → S
  let X := ↥m → S
  let U : A → ℝ := outsideWeight m w
  let W : X → ℝ := maskWeight m w
  let G (a : A) (x : X) := freezeOutside m f a x
  let L : A → ℂ := wordProductTest (fun i : {i : I // i ∉ m} => P i.val)
  let Q : X → ℂ := wordProductTest (fun i : ↥m => P i.val)
  have hsplit (x : I → S) :
      wordProductTest P x = L (maskWords m x).2 * Q (maskWords m x).1 := by
    have H := Fintype.prod_subtype_mul_prod_subtype (· ∈ m) (fun i => P i (x i))
    simp only [L,Q,wordProductTest,maskWords,Equiv.coe_fn_mk]
    rw [mul_comm]
    convert H.symm using 2
    exact Finset.prod_congr (Finset.ext fun i => by simp) (fun i _ => rfl)
  have hcor : finiteWeightedInner (fun x : I → S => ∏ i, w i (x i)) f (wordProductTest P) =
      finiteWeightedInner (fun z : A × X => U z.1 * W z.2)
        (fun z => G z.1 z.2) (fun z => L z.1 * Q z.2) := by
    unfold finiteWeightedInner
    apply Fintype.sum_equiv ((maskWords m).trans (Equiv.prodComm _ _))
    intro x
    change _ = ((U (maskWords m x).2 * W (maskWords m x).1 : ℝ):ℂ) *
      (f ((maskWords m).symm ((maskWords m x).1,(maskWords m x).2)) *
        star (L (maskWords m x).2 * Q (maskWords m x).1))
    rw [hsplit,mul_comm (U _)]
    change _ = ((maskWeight m w ((maskWords m x).1) *
      outsideWeight m w ((maskWords m x).2) : ℝ):ℂ) * _
    rw [show maskWeight m w ((maskWords m x).1) * outsideWeight m w ((maskWords m x).2) =
      ∏ i, w i (x i) from maskWords_product_weight m w x]
    rw [Prod.eta,Equiv.symm_apply_apply]
  rw [hcor,finiteWeightedInner_rect_right U W G L Q]
  unfold finiteWeightedInner
  refine (norm_sum_le _ _).trans_eq ?_
  apply Finset.sum_congr rfl
  intro a _
  have hU : 0 ≤ U a := Finset.prod_nonneg fun _ _ => hw _ _
  have hL : ‖L a‖ = 1 := by simp [L,wordProductTest,norm_prod,hP]
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hU,norm_star,hL,mul_one]
  rfl

theorem phaseFreezeScore_le_one {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (m : Finset I) (w : I → S → ℝ) (f : (I → S) → ℂ) (P : I → S → ℂ)
    (hw : ∀ i a, 0 ≤ w i a) (hw1 : ∀ i, ∑ a, w i a = 1)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hP : ∀ i a, ‖P i a‖ = 1)
    (a : {i : I // i ∉ m} → S) : phaseFreezeScore m w f P a ≤ 1 := by
  unfold phaseFreezeScore finiteWeightedInner
  refine (norm_sum_le _ _).trans ?_
  have hmass : ∑ x : ↥m → S, maskWeight m w x = 1 :=
    wordProductMass_total (fun i : ↥m => w i.val) (fun i => hw1 i.val)
  rw [← hmass]
  apply Finset.sum_le_sum
  intro x _
  have hw' : 0 ≤ maskWeight m w x := Finset.prod_nonneg fun i _ => hw i.val (x i)
  have hp : ‖wordProductTest (fun i : ↥m => P i.val) x‖ = 1 := by
    simp [wordProductTest,norm_prod,hP]
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw',norm_star,hp,mul_one]
  exact mul_le_of_le_one_right hw' (hf _)

/-- BKLM VI Lemma 7.6, with the fixed product witness retained pointwise:
its retained factors correlate with magnitude at least ε/2 on a set of
outside assignments of product-law mass at least ε/2. -/
theorem fixedMask_phaseOverlap_persistence {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (m : Finset I) (w : I → S → ℝ) (f : (I → S) → ℂ) (P : I → S → ℂ)
    (ε : ℝ) (hε : 0 ≤ ε) (hw : ∀ i a, 0 ≤ w i a) (hw1 : ∀ i, ∑ a, w i a = 1)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hP : ∀ i a, ‖P i a‖ = 1)
    (hcor : ε ≤ ‖finiteWeightedInner (fun x : I → S => ∏ i, w i (x i)) f (wordProductTest P)‖) :
    ε/2 ≤ ∑ a : {i : I // i ∉ m} → S,
      if ε/2 ≤ phaseFreezeScore m w f P a then outsideWeight m w a else 0 := by
  have H := finite_mass_ge_of_mean_ge (outsideWeight m w) (phaseFreezeScore m w f P)
    (t := ε/2) (M := 1) (d := ε/2)
    (fun a => Finset.prod_nonneg fun i _ => hw i.val (a i))
    (wordProductMass_total (fun i : {i : I // i ∉ m} => w i.val) (fun i => hw1 i.val))
    (by positivity) (by norm_num) (phaseFreezeScore_le_one m w f P hw hw1 hf hP)
    (by rw [show ε/2+ε/2=ε by ring]; exact hcor.trans (phaseFreezeScore_sum_ge_overlap m w f P hw hP))
  simpa only [div_one] using H

/-- Persistence also holds after independently sampling the retain mask at
any Bernoulli density; the retained product still uses the original factors. -/
theorem randomMask_phaseOverlap_persistence {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (w : I → S → ℝ) (f : (I → S) → ℂ) (P : I → S → ℂ)
    (ε : ℝ) (hε : 0 ≤ ε) (hw : ∀ i a, 0 ≤ w i a) (hw1 : ∀ i, ∑ a, w i a = 1)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hP : ∀ i a, ‖P i a‖ = 1)
    (hcor : ε ≤ ‖finiteWeightedInner (fun x : I → S => ∏ i, w i (x i)) f (wordProductTest P)‖) :
    ε/2 ≤ ∑ m : Finset I, mixtureMaskMass p m *
      ∑ a : {i : I // i ∉ m} → S,
        if ε/2 ≤ phaseFreezeScore m w f P a then outsideWeight m w a else 0 := by
  calc
    _ = ∑ m : Finset I, mixtureMaskMass p m * (ε/2) := by
      rw [← Finset.sum_mul,mixtureMaskMass_total,one_mul]
    _ ≤ _ := Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left
      (fixedMask_phaseOverlap_persistence m w f P ε hε hw hw1 hf hP hcor)
      (mixtureMaskMass_nonneg p hp hp1 m)

end Green17
