module
public import Green17.JointHybridLaw
public import Green17.HybridThirdMoment
public import Green17.ModeInfluences

public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17

variable {n : ℕ}

@[expose] noncomputable def hybridRowPolynomial (b : Fin n → Bool) (c : (Fin n → Fin 3) → ℝ)
    (x : (i : Fin n) → RoleHybridSite (b i)) : ℝ :=
  ∑ k, c k * ∏ i, roleHybridSiteMode (b i) (k i) (x i)

@[expose] noncomputable def jointHybridPolynomial (b : Fin n → Bool) (j : Fin 3)
    (c : (Fin n → Fin 3) → ℝ) (x : (i : Fin n) → JointHybridBlock (b i)) : ℝ :=
  hybridRowPolynomial b c (fun i => jointHybridRole (b i) j (x i))

@[expose] noncomputable def jointHybridLaw (b : Fin n → Bool) :
    Measure ((i : Fin n) → JointHybridBlock (b i)) :=
  Measure.pi (fun i => jointHybridBlockMeasure (b i))

instance (b : Fin n → Bool) : IsProbabilityMeasure (jointHybridLaw b) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun i => jointHybridBlockMeasure (b i))))

theorem jointHybridPolynomial_pow_integral (b : Fin n → Bool) (j : Fin 3)
    (c : (Fin n → Fin 3) → ℝ) (p : ℕ) :
    (∫ x, (jointHybridPolynomial b j c x)^p ∂jointHybridLaw b) =
      ∫ x, (hybridRowPolynomial b c x)^p ∂Measure.pi (fun i => roleHybridSiteMeasure (b i)) := by
  let m := measurePreserving_jointHybridRoleRow b j
  let f : (i : Fin n) → JointHybridBlock (b i) → RoleHybridSite (b i) :=
    fun i => jointHybridRole (b i) j
  let g := fun x => (hybridRowPolynomial b c x)^p
  have hg : Integrable g (Measure.pi (fun i => roleHybridSiteMeasure (b i))) :=
    roleHybridMode_integrable_pow b c p
  have hm : AEStronglyMeasurable g (Measure.map (fun x i => f i (x i)) (jointHybridLaw b)) := by
    change AEStronglyMeasurable g (Measure.map (fun x i => f i (x i))
      (Measure.pi (fun i => jointHybridBlockMeasure (b i))))
    rw [m.map_eq]
    exact hg.aestronglyMeasurable
  exact (integral_map m.measurable.aemeasurable hm).symm.trans (congrArg (integral · g) m.map_eq)

theorem jointHybridPolynomial_integrable_pow (b : Fin n → Bool) (j : Fin 3)
    (c : (Fin n → Fin 3) → ℝ) (p : ℕ) :
    Integrable (fun x => (jointHybridPolynomial b j c x)^p) (jointHybridLaw b) := by
  let m := measurePreserving_jointHybridRoleRow b j
  have h : Integrable (fun x => (hybridRowPolynomial b c x)^p)
      (Measure.pi (fun i => roleHybridSiteMeasure (b i))) := roleHybridMode_integrable_pow b c p
  rw [← m.map_eq] at h
  exact h.comp_measurable m.measurable

theorem jointHybridPolynomial_second (b : Fin n → Bool) (j : Fin 3)
    (c : (Fin n → Fin 3) → ℝ) :
    (∫ x, (jointHybridPolynomial b j c x)^2 ∂jointHybridLaw b) = ∑ k, (c k)^2 := by
  rw [jointHybridPolynomial_pow_integral]
  exact roleHybridMode_second b c

theorem jointHybridPolynomial_fourth (b : Fin n → Bool) (j : Fin 3)
    (c : (Fin n → Fin 3) → ℝ) (d : ℕ) (hc : ∀ k, d < varyingDegree k → c k = 0) :
    (∫ x, (jointHybridPolynomial b j c x)^4 ∂jointHybridLaw b) ≤
      ((36:ℝ)^(2*d) * ∑ k, (c k)^2)^2 := by
  rw [jointHybridPolynomial_pow_integral]
  exact roleHybridMode_fourth b d c hc

/-- In the actual joint input law, the active polynomial in one role has
third moment bounded in terms of its coefficient influence. -/
theorem jointHybridPolynomial_active_third (b : Fin n → Bool) (j : Fin 3)
    (c : (Fin n → Fin 3) → ℝ) (i : Fin n) (d : ℕ) (hc : ∀ k, d < varyingDegree k → c k = 0) :
    (∫ x, |jointHybridPolynomial b j (activeModeCoeffs c i) x|^3 ∂jointHybridLaw b) ≤
      (36:ℝ)^(2*d) * (modeInfluence c i * Real.sqrt (modeInfluence c i)) := by
  let v := jointHybridPolynomial b j (activeModeCoeffs c i)
  have hi₁ : Integrable v (jointHybridLaw b) := by
    simpa only [pow_one, v] using jointHybridPolynomial_integrable_pow b j (activeModeCoeffs c i) 1
  have hi₂ : Integrable (fun x => (v x)^2) (jointHybridLaw b) :=
    jointHybridPolynomial_integrable_pow b j (activeModeCoeffs c i) 2
  have hi₄ : Integrable (fun x => (v x)^4) (jointHybridLaw b) :=
    jointHybridPolynomial_integrable_pow b j (activeModeCoeffs c i) 4
  have hm₁ : MemLp (fun x => |v x|) 2 (jointHybridLaw b) :=
    (memLp_two_iff_integrable_sq hi₁.abs.aestronglyMeasurable).2 (by simpa only [sq_abs] using hi₂)
  have hm₂ : MemLp (fun x => (v x)^2) 2 (jointHybridLaw b) :=
    (memLp_two_iff_integrable_sq hi₂.aestronglyMeasurable).2
      (by simpa only [← pow_mul, Nat.reduceMul] using hi₄)
  have h₂ := jointHybridPolynomial_second b j (activeModeCoeffs c i)
  have h₄ := jointHybridPolynomial_fourth b j (activeModeCoeffs c i) d
    (activeModeCoeffs_degree c i d hc)
  rw [activeModeCoeffs_energy] at h₂ h₄
  refine integral_third_le_influence v (by simpa using hm₁) (by simpa using hm₂)
    (by positivity) (modeInfluence_nonneg c i) h₂.le ?_
  simpa only [mul_pow] using h₄

#print axioms jointHybridPolynomial_active_third
end Green17.PhaseHaar
