module
public import Green17.CharacteristicRefinement
public import Green17.ShiftedCharacteristicQuantization

/-! Energy increment for any continuity-grid parameters chosen after the witness. -/
public section
open scoped BigOperators
namespace Green17.CharacteristicRefinement
open FiniteFactorEnergy CharacteristicQuantization
open Classical

theorem shifted_quantized_refine_gain {X Y : Type*} [Fintype X] [Fintype Y]
    (w f : X → ℝ) (a : X → Y) (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (V : X → ℂ) (δ M o₁ o₂ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hM : 4/δ ≤ M)
    (hV : energy w V ≤ 1) (hcor : δ ≤ ‖finiteWeightedInner w (residual w f a) V‖) :
    let b (x : X) := shiftedFiniteLabel M o₁ o₂ (δ/8) (by positivity) (V x)
    factorEnergy w f a + δ^2/16 ≤ factorEnergy w f (fun x => (a x,b x)) := by
  have hq : 0 < δ/8 := by positivity
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity : 0 < 4/δ) hM
  let b (x : X) := shiftedFiniteLabel M o₁ o₂ (δ/8) hq (V x)
  let Q (x : X) := shiftedValue o₁ o₂ (δ/8) ((b x).map Subtype.val)
  have hres := residual_unit_bound w f a hw hf0 hf1
  have hcval : ∀ U, corr w (residual w f a) U = finiteWeightedInner w (residual w f a) U := by
    intro U
    simp [corr,finiteWeightedInner,mul_assoc]
  obtain ⟨_,hpower,hcorr⟩ := shifted_quantized_witness w hw hw1 (residual w f a) V
    1 M o₁ o₂ (δ/8) (by norm_num) hres hM0 hq (by linarith) hV
  have hfrac : 1/M ≤ δ/4 := by
    apply (div_le_iff₀ hM0).mpr
    have H := (div_le_iff₀ hδ).mp hM
    linarith
  have herror : ‖finiteWeightedInner w (residual w f a) V -
      finiteWeightedInner w (residual w f a) Q‖ ≤ δ/2 := by
    rw [← hcval,← hcval]
    exact hcorr.trans (by linarith)
  have hQ : δ/2 ≤ ‖finiteWeightedInner w (residual w f a) Q‖ := by
    let A := finiteWeightedInner w (residual w f a) V
    let B := finiteWeightedInner w (residual w f a) Q
    have h := norm_add_le (A-B) B
    rw [sub_add_cancel] at h
    change δ ≤ ‖A‖ at hcor
    change ‖A-B‖ ≤ δ/2 at herror
    linarith only [h,hcor,herror]
  have hgain := refine_energy_gain w f a (fun x => (a x,b x)) Prod.fst (fun _ => rfl)
    hw (fun z => shiftedValue o₁ o₂ (δ/8) (z.2.map Subtype.val))
    (δ/2) 4 (by positivity) (by norm_num) hpower hQ
  simpa only [factorEnergy,show (δ/2)^2/4=δ^2/16 by ring] using hgain

/-- The inverse outputs the witness first. All later choices of admissible
cutoffs and shifts (in particular those made from its limit laws) preserve
the quantitative energy increment. -/
theorem ternary_characteristic_shifted_step (ε : ℝ) (hε : 0 < ε) :
    ∃ (D : ℕ) (δ : ℝ) (_ : 0 < δ), δ ≤ 1 ∧
      ∀ (n : ℕ) {Y : Type} [Fintype Y] (f : TWord n → ℝ) (a : TWord n → Y)
        (g h : TWord n → ℂ),
        (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) →
        (∀ x, ‖g x‖ ≤ 1) → (∀ x, ‖h x‖ ≤ 1) →
        ε ≤ ‖tensorCorr ternaryBaseMass g (residual (tensorWordMass ternaryNoiseWeight) f a) h‖ →
        ∃ (P : UnitPhaseWord (Fin n) (Fin 3)) (L : TWord n → ℂ),
          (∀ i, P.val i 0 = 1) ∧
          (∀ k, D < ternaryWordDegree k → complexTernaryCoeff L k = 0) ∧
          (∑ x, tensorWordMass ternaryNoiseWeight x * ‖L x‖^2) ≤ 1 ∧
          ∀ M o₁ o₂ : ℝ, 4/δ ≤ M →
            let b (x : TWord n) := shiftedFiniteLabel M o₁ o₂ (δ/8) (by positivity)
              (L x * wordProductTest P.val x)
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
  exact ⟨P,L,hP,hL,hLE,fun M o₁ o₂ hM =>
    shifted_quantized_refine_gain w f a hw hw1 hf0 hf1 _ δ M o₁ o₂ hδ hδ1 hM hV
      ((min_le_left _ _).trans hcor)⟩

#print axioms shifted_quantized_refine_gain
#print axioms ternary_characteristic_shifted_step
end Green17.CharacteristicRefinement
