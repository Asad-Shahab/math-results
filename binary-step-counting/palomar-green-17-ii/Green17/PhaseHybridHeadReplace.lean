module
public import Green17.PhaseHybridSeparateSite

public section
open MeasureTheory
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17

variable {n : ℕ}

@[expose] def headHybridFlags (b : Bool) (r : Fin n → Bool) : Fin (n+1) → Bool :=
  Fin.cons b r

@[expose] noncomputable def jointHybridPhaseValue (b : Fin (n+1) → Bool)
    (c : Fin 3 → (Fin (n+1) → Fin 3) → ℝ) : ℂ :=
  ∫ x, jointHybridTestPhase b c x ∂jointHybridLaw b

/-- Replace the input at the first coordinate, with any fixed configuration
of ternary and Gaussian blocks on the other coordinates. -/
theorem jointHybrid_replace_head (r : Fin n → Bool)
    (c : Fin 3 → (Fin (n+1) → Fin 3) → ℝ) (d : ℕ)
    (hc : ∀ j k, d < varyingDegree k → c j k = 0) :
    ‖jointHybridPhaseValue (headHybridFlags false r) c -
      jointHybridPhaseValue (headHybridFlags true r) c‖ ≤
      (216*36^(2*d):ℝ) *
        ∑ j, modeInfluence (c j) 0 * Real.sqrt (modeInfluence (c j) 0) := by
  let L := headHybridFlags false r
  let R := headHybridFlags true r
  let A := fun z : JointHybridRest L 0 => ∑ j, siteSliceCoefficient L j (c j) 0 0 z
  let a := fun z : JointHybridRest L 0 => fun e : PhaseScoreIndex =>
    siteSliceCoefficient L e.1 (c e.1) 0 e.2.succ z
  have h := jointSite_phase_replace_product (jointHybridRestLaw L 0) A a
    (jointHybridSitePhase_integrable L c 0) (jointHybridSitePhase_integrable R c 0)
    (jointHybrid_site_linear_integrable L c 0) (jointHybrid_site_linear_integrable R c 0)
  have h₁ := jointHybrid_active_third_integral_eq_site L c 0
  have h₂ := jointHybrid_active_third_integral_eq_site R c 0
  have hv₁ := jointHybrid_active_sum_third L c 0 d hc
  have hv₂ := jointHybrid_active_sum_third R c 0 d hc
  change ‖jointHybridPhaseValue L c - jointHybridPhaseValue R c‖ ≤ _
  rw [jointHybridPhaseValue, jointHybridPhaseValue, jointHybridTestPhase_integral_eq_site L c 0,
    jointHybridTestPhase_integral_eq_site R c 0]
  refine h.trans ?_
  rw [h₁] at hv₁
  rw [h₂] at hv₂
  let S : ℝ := ∑ j, modeInfluence (c j) 0 * Real.sqrt (modeInfluence (c j) 0)
  let C : ℝ := 27*36^(2*d)
  have hvL : (∫ zx : JointHybridRest L 0 × JointHybridBlock false,
    |jointSiteLinear false (a zx.1) zx.2|^3
      ∂(jointHybridRestLaw L 0).prod (jointHybridBlockMeasure false)) ≤ C*S := hv₁
  have hvR : (∫ zx : JointHybridRest L 0 × JointHybridBlock true,
    |jointSiteLinear true (a zx.1) zx.2|^3
      ∂(jointHybridRestLaw L 0).prod (jointHybridBlockMeasure true)) ≤ C*S := hv₂
  calc
    _ ≤ 4*(C*S + C*S) := mul_le_mul_of_nonneg_left (add_le_add hvL hvR) (by norm_num)
    _ = _ := by dsimp [C,S]; ring

#print axioms jointHybrid_replace_head
end Green17.PhaseHaar
