module
public import Green17.CharacteristicQuantization
public import Green17.FiniteFactorGain
public import Green17.TernaryLowDegreeProjection

/-! Positive uniform characteristic-partition energy gain from the middle inverse. -/
public section
open scoped BigOperators
namespace Green17
namespace CharacteristicRefinement
open FiniteFactorEnergy CharacteristicQuantization
open Classical

@[expose] noncomputable def factorEnergy {X Y : Type*} [Fintype X]
    (w f : X → ℝ) (a : X → Y) : ℝ :=
  ∑ x, w x * (cellMean w f a (a x))^2

@[expose] noncomputable def residual {X Y : Type*} [Fintype X]
    (w f : X → ℝ) (a : X → Y) (x : X) : ℂ :=
  ((f x - cellMean w f a (a x) : ℝ) : ℂ)

theorem residual_unit_bound {X Y : Type*} [Fintype X]
    (w f : X → ℝ) (a : X → Y) (hw : ∀ x, 0 ≤ w x)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) (x : X) :
    ‖residual w f a x‖ ≤ 1 := by
  have h₀ := cellMean_nonneg w f a (a x) hw hf0
  have h₁ := cellMean_le_one w f a (a x) hw hf1
  rw [residual,Complex.norm_real,Real.norm_eq_abs,abs_le]
  constructor <;> linarith [hf0 x,hf1 x]

theorem factorEnergy_mem {X Y : Type*} [Fintype X]
    (w f : X → ℝ) (a : X → Y) (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    0 ≤ factorEnergy w f a ∧ factorEnergy w f a ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _)
  · rw [← hw1]
    apply Finset.sum_le_sum
    intro x _
    calc
      _ ≤ w x * (1 : ℝ)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (cellMean_nonneg w f a _ hw hf0) (cellMean_le_one w f a _ hw hf1) 2) (hw x)
      _ = _ := by simp

/-- A bounded-energy residual witness gives a finite product-cell refinement
by quantization, with quantitative energy increment. -/
theorem quantized_refine_gain {X Y : Type*} [Fintype X] [Fintype Y]
    (w f : X → ℝ) (a : X → Y) (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (V : X → ℂ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hV : energy w V ≤ 1) (hcor : δ ≤ ‖finiteWeightedInner w (residual w f a) V‖) :
    ∃ b : X → ↥(bins (4/δ) (δ/8)),
      (∀ x, ‖clip (4/δ) (V x)-binValue (δ/8) (b x).val‖ ≤ δ/4) ∧
      factorEnergy w f a + δ^2/16 ≤ factorEnergy w f (fun x => (a x,b x)) := by
  have hres := residual_unit_bound w f a hw hf0 hf1
  have hcval : ∀ U, corr w (residual w f a) U = finiteWeightedInner w (residual w f a) U := by
    intro U
    simp [corr,finiteWeightedInner,mul_assoc]
  obtain ⟨label,hl,happrox,hpower,hcorr⟩ := exists_quantized_witness w hw hw1 (residual w f a) V
    1 (4/δ) (δ/8) (by norm_num) hres (by positivity) (by positivity) (by linarith) hV
  let b (x : X) : ↥(bins (4/δ) (δ/8)) := ⟨label x,hl x⟩
  let Q (x : X) := binValue (δ/8) (b x).val
  refine ⟨b,fun x => (happrox x).trans_eq (by ring),?_⟩
  have herror : ‖finiteWeightedInner w (residual w f a) V -
      finiteWeightedInner w (residual w f a) Q‖ ≤ δ/2 := by
    rw [← hcval,← hcval]
    change ‖corr w (residual w f a) V -
      corr w (residual w f a) (fun x => binValue (δ/8) (label x))‖ ≤ _
    exact hcorr.trans_eq (by field_simp; ring)
  have hQ : δ/2 ≤ ‖finiteWeightedInner w (residual w f a) Q‖ := by
    let A := finiteWeightedInner w (residual w f a) V
    let B := finiteWeightedInner w (residual w f a) Q
    have h := norm_add_le (A-B) B
    rw [sub_add_cancel] at h
    change δ ≤ ‖A‖ at hcor
    change ‖A-B‖ ≤ δ/2 at herror
    linarith only [h,hcor,herror]
  have hgain := refine_energy_gain w f a (fun x => (a x,b x)) Prod.fst (fun _ => rfl)
    hw (fun z => binValue (δ/8) z.2.val) (δ/2) 4 (by positivity) (by norm_num) hpower hQ
  simpa only [factorEnergy,show (δ/2)^2/4=δ^2/16 by ring] using hgain

abbrev TWord (n : ℕ) := Fin n → Fin 3

theorem ternaryWordMass_mem (n : ℕ) :
    (∀ x : TWord n, 0 ≤ tensorWordMass ternaryNoiseWeight x) ∧
      (∑ x : TWord n, tensorWordMass ternaryNoiseWeight x) = 1 := by
  constructor
  · intro x
    exact Finset.prod_nonneg fun i _ => by norm_num [ternaryNoiseWeight]
  · unfold tensorWordMass
    rw [← Fintype.prod_sum (fun _ : Fin n => ternaryNoiseWeight)]
    simp [ternaryNoiseWeight]

/-- If the residual fails middle-coordinate control at threshold ε, adjoining a
single quantized product-times-low-degree witness increases conditional-mean energy. -/
theorem ternary_characteristic_one_step_with_norm (ε : ℝ) (hε : 0 < ε) :
    ∃ (D : ℕ) (δ : ℝ), 0 < δ ∧ δ ≤ 1 ∧
      ∀ (n : ℕ) {Y : Type} [Fintype Y] (f : TWord n → ℝ) (a : TWord n → Y)
        (g h : TWord n → ℂ),
        (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) →
        (∀ x, ‖g x‖ ≤ 1) → (∀ x, ‖h x‖ ≤ 1) →
        ε ≤ ‖tensorCorr ternaryBaseMass g (residual (tensorWordMass ternaryNoiseWeight) f a) h‖ →
        ∃ (P : UnitPhaseWord (Fin n) (Fin 3)) (L : TWord n → ℂ)
          (b : TWord n → ↥(bins (4/δ) (δ/8))),
          (∀ i, P.val i 0 = 1) ∧
          (∀ k, D < ternaryWordDegree k → complexTernaryCoeff L k = 0) ∧
          (∑ x, tensorWordMass ternaryNoiseWeight x * ‖L x‖^2) ≤ 1 ∧
          (∀ x, ‖clip (4/δ) (L x * wordProductTest P.val x)-binValue (δ/8) (b x).val‖ ≤ δ/4) ∧
          factorEnergy (tensorWordMass ternaryNoiseWeight) f a + δ^2/16 ≤
          factorEnergy (tensorWordMass ternaryNoiseWeight) f (fun x => (a x,b x)) := by
  obtain ⟨D,δ₀,hδ₀,H⟩ := ternary_global_inverse_product_correlation ε hε
  let δ := min δ₀ 1
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  have hδ1 : δ ≤ 1 := min_le_right _ _
  refine ⟨D,δ,hδ,hδ1,?_⟩
  intro n Y inst f a g h hf0 hf1 hg hh hfail
  let w := tensorWordMass (n := n) ternaryNoiseWeight
  obtain ⟨hw,hw1⟩ := ternaryWordMass_mem n
  obtain ⟨P,L,hP,hL,hLE,hcor⟩ :=
    H n (residual w f a) g h (residual_unit_bound w f a hw hf0 hf1) hg hh hfail
  have hV : energy w (fun x => L x * wordProductTest P.val x) ≤ 1 := by
    have hphase (x : TWord n) : ‖wordProductTest P.val x‖ = 1 := by
      simp [wordProductTest,norm_prod,P.property]
    simpa [energy,Complex.norm_mul,hphase] using hLE
  obtain ⟨b,hb,hgain⟩ := quantized_refine_gain w f a hw hw1 hf0 hf1
    (fun x => L x * wordProductTest P.val x) δ hδ hδ1 hV ((min_le_left _ _).trans hcor)
  exact ⟨P,L,b,hP,hL,hLE,hb,hgain⟩

theorem ternary_characteristic_one_step (ε : ℝ) (hε : 0 < ε) :
    ∃ (D : ℕ) (δ : ℝ), 0 < δ ∧ δ ≤ 1 ∧
      ∀ (n : ℕ) {Y : Type} [Fintype Y] (f : TWord n → ℝ) (a : TWord n → Y)
        (g h : TWord n → ℂ),
        (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) →
        (∀ x, ‖g x‖ ≤ 1) → (∀ x, ‖h x‖ ≤ 1) →
        ε ≤ ‖tensorCorr ternaryBaseMass g (residual (tensorWordMass ternaryNoiseWeight) f a) h‖ →
        ∃ (P : UnitPhaseWord (Fin n) (Fin 3)) (L : TWord n → ℂ)
          (b : TWord n → ↥(bins (4/δ) (δ/8))),
          (∀ i, P.val i 0 = 1) ∧
          (∀ k, D < ternaryWordDegree k → complexTernaryCoeff L k = 0) ∧
          (∀ x, ‖clip (4/δ) (L x * wordProductTest P.val x)-binValue (δ/8) (b x).val‖ ≤ δ/4) ∧
          factorEnergy (tensorWordMass ternaryNoiseWeight) f a + δ^2/16 ≤
          factorEnergy (tensorWordMass ternaryNoiseWeight) f (fun x => (a x,b x)) := by
  obtain ⟨D,δ,hδ,hδ1,H⟩ := ternary_characteristic_one_step_with_norm ε hε
  refine ⟨D,δ,hδ,hδ1,?_⟩
  intro n Y inst f a g h hf0 hf1 hg hh hbad
  obtain ⟨P,L,b,hP,hL,_,hb,hgain⟩ := H n f a g h hf0 hf1 hg hh hbad
  exact ⟨P,L,b,hP,hL,hb,hgain⟩

#print axioms quantized_refine_gain
#print axioms ternary_characteristic_one_step
#print axioms ternary_characteristic_one_step_with_norm
end CharacteristicRefinement
end Green17
