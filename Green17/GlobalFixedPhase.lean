module
public import Green17.GlobalFrequentPhase
public import Green17.PhaseThinMaskLaw
public import Green17.PhaseModulatedStability
public import Green17.TernaryComplexStability

/-! From global phase recurrence to positive ordinary ternary noise
stability and dimension-independent low-degree energy. -/

public section
open scoped BigOperators
namespace Green17
namespace GlobalFixedPhase
open Classical FixedPhaseThinning PhaseModulatedStability

theorem boolMask_eq_maskFinset {n : ℕ} (c : Fin n → Bool) : boolMask c = maskFinset c := rfl

theorem bernoulliWeight_eq_wordMass {n : ℕ} (p : ℝ) (b : Fin n → Bool) :
    bernoulliWeight (fun _ => p) b = bernoulliWordMass p b := rfl

theorem fixedPhaseOverlapMass_eq_maskSum {n : ℕ} {S : Type*} [Fintype S]
    (p : ℝ) (w : Fin n → S → ℝ) (f : (Fin n → S) → ℂ) (G : Fin n → S → ℂ) (η : ℝ) :
    fixedPhaseOverlapMass p w f G η =
      ∑ b : Fin n → Bool, bernoulliWordMass p b * phaseExteriorMass (maskFinset b) w f G η := by
  unfold fixedPhaseOverlapMass phaseExteriorMass outsideWeight
  simp only [boolMask_eq_maskFinset,bernoulliWeight_eq_wordMass]
  apply Finset.sum_congr rfl
  intro b _
  congr 1

/-- Unconditioned parent/exterior thinning, when a fixed global phase is
frequent on a positive mass of independent Bernoulli parent masks. -/
theorem fixedPhaseOverlapMass_of_global {n : ℕ} {S : Type*} [Fintype S]
    (σ : S) (ρ γ q δ τ K : ℝ) (w : Fin n → S → ℝ)
    (f : (Fin n → S) → ℂ) (G : UnitPhaseWord (Fin n) S)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hq : 0 ≤ q) (hτ : 0 < τ) (hγK : γ*K ≤ (τ/4)^2/2)
    (hw : ∀ i v, 0 ≤ w i v) (hw1 : ∀ i, ∑ v, w i v = 1) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hm : δ ≤ ∑ a : Fin n → Bool,
      if q ≤ frequentPhaseMass (maskFinset a) σ w f G.val τ K then bernoulliWordMass ρ a else 0) :
    δ*(q*(τ/4)) ≤ fixedPhaseOverlapMass (ρ*γ) w f G.val (τ/4) := by
  rw [fixedPhaseOverlapMass_eq_maskSum, ← phase_thin_mask_expectation ρ γ
    (fun m => phaseExteriorMass m w f G.val (τ/4))]
  have hqτ : 0 ≤ q*(τ/4) := by positivity
  refine (mul_le_mul_of_nonneg_right hm hqτ).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a _
  have ha : 0 ≤ bernoulliWordMass ρ a := bernoulliWordMass_nonneg ρ hρ hρ1 a
  by_cases h : q ≤ frequentPhaseMass (maskFinset a) σ w f G.val τ K
  · rw [ite_eq_left h]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h (by positivity)).trans
      (frequentPhaseMass_thin_fixed (maskFinset a) σ w f G.val τ K γ hτ hγ hγ1
        hw hw1 hf G.property hγK)) ha
  · rw [ite_eq_right h, zero_mul]
    apply mul_nonneg ha
    apply Finset.sum_nonneg
    intro b _
    apply mul_nonneg (bernoulliWeight_nonneg _ (fun _ => hγ) (fun _ => hγ1) _)
    unfold phaseExteriorMass
    apply Finset.sum_nonneg
    intro z _
    split
    · exact Finset.prod_nonneg fun i _ => hw i.val (z i)
    · exact le_rfl

theorem ternaryComplexNoiseStability_re_eq {n : ℕ} (r : ℝ) (g : (Fin n → Fin 3) → ℂ) :
    (ternaryComplexNoiseStability r g).re = ternaryComplexStability r g := by
  unfold ternaryComplexNoiseStability ternaryComplexStability
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.ofReal_re]

/-- Fixed global phase recurrence transferred directly to positive stability. -/
theorem ternary_stability_of_global_frequent (ρ q δ τ K : ℝ)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hq : 0 < q) (hδ : 0 < δ) (hτ : 0 < τ) :
    ∃ r L : ℝ, 0 ≤ r ∧ r < 1 ∧ 0 < L ∧
      ∀ {n : ℕ} (σ : Fin 3) (f : (Fin n → Fin 3) → ℂ)
        (G : UnitPhaseWord (Fin n) (Fin 3)),
        (∀ x, ‖f x‖ ≤ 1) →
        (δ ≤ ∑ a : Fin n → Bool, if q ≤ frequentPhaseMass (maskFinset a) σ
          (fun _ => ternaryNoiseWeight) f G.val τ K then bernoulliWordMass ρ a else 0) →
        L ≤ ternaryComplexStability r (modulate f G.val) := by
  obtain ⟨γ,hγ,hγ1,hγK⟩ := exists_positive_thinning_rate τ K hτ
  let κ := ρ*γ
  have hκ : 0 < κ := mul_pos hρ hγ
  have hκ1 : κ ≤ 1 := (mul_le_of_le_one_right hρ.le hγ1).trans hρ1
  refine ⟨1-κ,(τ/4)^2*(δ*(q*(τ/4))),sub_nonneg.mpr hκ1,by linarith,by positivity,?_⟩
  intro n σ f G hf hm
  have H := fixedPhaseOverlapMass_of_global σ ρ γ q δ τ K (fun _ => ternaryNoiseWeight)
    f G hρ.le hρ1 hγ.le hγ1 hq.le hτ hγK (fun _ _ => by norm_num [ternaryNoiseWeight])
    (fun _ => by norm_num [ternaryNoiseWeight]) hf hm
  have HS := ternary_stability_ge_fixedPhase_overlap κ (τ/4) (δ*(q*(τ/4))) f G.val
    hκ.le hκ1 (by positivity) G.property H
  rw [ternaryComplexNoiseStability_re_eq] at HS
  exact HS

theorem ternary_low_degree_of_global_frequent (ρ q δ τ K : ℝ)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hq : 0 < q) (hδ : 0 < δ) (hτ : 0 < τ) :
    ∃ D : ℕ, ∃ L : ℝ, 0 < L ∧
      ∀ {n : ℕ} (σ : Fin 3) (f : (Fin n → Fin 3) → ℂ)
        (G : UnitPhaseWord (Fin n) (Fin 3)),
        (∀ x, ‖f x‖ ≤ 1) →
        (δ ≤ ∑ a : Fin n → Bool, if q ≤ frequentPhaseMass (maskFinset a) σ
          (fun _ => ternaryNoiseWeight) f G.val τ K then bernoulliWordMass ρ a else 0) →
        L ≤ ∑ k ∈ Finset.univ.filter (fun k => ternaryWordDegree k ≤ D),
          ternaryComplexCoefficientEnergy (modulate f G.val) k := by
  obtain ⟨r,L,hr,hr1,hL,H⟩ := ternary_stability_of_global_frequent ρ q δ τ K hρ hρ1 hq hδ hτ
  obtain ⟨D,HD⟩ := ternaryComplexStability_low_degree r L hr hr1 hL
  refine ⟨D,L/2,by positivity,?_⟩
  intro n σ f G hf hm
  exact HD (modulate f G.val)
    (fun x => (norm_modulate f G.val G.property x).trans_le (hf x)) (H σ f G hf hm)


/-- Consume the original parent-frequency and local shortlist hypotheses
directly and obtain one product modulation with positive low-degree mass. -/
theorem ternary_low_degree_of_frequent_parents (σ : Fin 3) (N : ℕ)
    (p ε τ q K R : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hε : 0 < ε) (hτ : 0 < τ) (hq : 0 < q) (hK : 0 ≤ K) (hR : 0 ≤ R) :
    ∃ D : ℕ, ∃ L : ℝ, 0 < L ∧ ∀ (n : ℕ) (f : (Fin n → Fin 3) → ℂ),
      (∀ x, ‖f x‖ ≤ 1) →
      (∀ (m : Finset (Fin n)) (z : {i : Fin n // i ∉ m} → Fin 3),
        ∃ A : Finset (UnitPhaseWord (Fin n) (Fin 3)), A.card ≤ N ∧
          ∀ P : UnitPhaseWord (Fin n) (Fin 3),
            τ/2 ≤ phaseSliceScore (fun i => i ∈ m) (fun _ => ternaryNoiseWeight) f P.val z →
              ∃ Q ∈ A, maskedPhaseDistance m σ P.val Q.val ≤ R) →
      (ε ≤ ∑ a : Fin n → Bool, if ∃ P : UnitPhaseWord (Fin n) (Fin 3),
        q ≤ frequentPhaseMass (maskFinset a) σ (fun _ => ternaryNoiseWeight) f P.val τ K
        then bernoulliWordMass p a else 0) →
      ∃ G : UnitPhaseWord (Fin n) (Fin 3), (∀ i, G.val i σ = 1) ∧
        L ≤ ∑ k ∈ Finset.univ.filter (fun k => ternaryWordDegree k ≤ D),
          ternaryComplexCoefficientEnergy (modulate f G.val) k := by
  obtain ⟨C,δ,hδ,H⟩ := global_frequent_phase_of_parents σ N p ε τ q K R hp hp1 hε hτ hq hK hR
  have hchild := FairChildMaskLaw.childParameters p hp hp1
  obtain ⟨D,L,hL,HL⟩ := ternary_low_degree_of_global_frequent
    (FairChildMaskLaw.childBias p) (q*(τ/2)) δ (τ/2) C
    hchild.1 hchild.2.1.le (by positivity) hδ (by positivity)
  refine ⟨D,L,hL,?_⟩
  intro n f hf hloc hparents
  obtain ⟨G,hG,hm⟩ := H n (fun _ => ternaryNoiseWeight) f
    (fun _ _ => by norm_num [ternaryNoiseWeight]) (fun _ => by norm_num [ternaryNoiseWeight])
    hf hloc hparents
  exact ⟨G,hG,HL σ f G hf hm⟩

#print axioms ternary_low_degree_of_frequent_parents
#print axioms fixedPhaseOverlapMass_of_global
#print axioms ternary_stability_of_global_frequent
#print axioms ternary_low_degree_of_global_frequent
end GlobalFixedPhase
end Green17

