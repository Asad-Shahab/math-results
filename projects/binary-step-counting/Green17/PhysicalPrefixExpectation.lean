module
public import Green17.PhysicalPrefixExperiment

public section
open MeasureTheory ProbabilityTheory WithLp
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct

theorem measurable_roleHybridSiteMode (b : Bool) (k : Fin 3) :
    Measurable (roleHybridSiteMode b k) := by
  cases b
  · exact measurable_of_finite _
  · change Measurable (gaussianPairMode k)
    unfold gaussianPairMode
    split <;> split <;> fun_prop

theorem measurable_jointHybridPolynomial {n : ℕ} (b : Fin n → Bool) (j : Fin 3)
    (c : (Fin n → Fin 3) → ℝ) :
    Measurable (jointHybridPolynomial b j c) := by
  unfold jointHybridPolynomial hybridRowPolynomial
  exact Finset.measurable_sum _ (fun w _ => measurable_const.mul
    (Finset.measurable_prod _ fun s _ =>
      (measurable_roleHybridSiteMode (b s) (w s)).comp
        ((measurable_jointHybridRole (b s) j).comp (measurable_pi_apply s))))

variable (N : ℕ → ℕ) {m i : ℕ}

/-- Equality of characteristic tests, with exact laws on both sides. -/
theorem physicalPrefixExpectation_eq {J : Type*} [Fintype J] (hm : m ≤ N i)
    (c : J → (Fin (N i) → Fin 3) → ℝ) (role : J → Fin 3) (β : J → ℝ) (t : ℝ) :
    let μ := Measure.pi (fun _ : Fin m => (ternaryPhaseProbability : Measure ternaryPhaseSupport))
    (∫ y, smoothPhase t (∑ j, β j * jointHybridPolynomial (physicalPrefixMask N m)
      (role j) (c j) y) ∂jointHybridLaw (physicalPrefixMask N m)) =
    (∫ a, ∫ x, smoothPhase t (∑ j, β j * physicalTernaryPrefixPolynomial N a (role j) (c j) x)
      ∂std (FullAtomSpace N i) ∂μ) := by
  let μ := Measure.pi (fun _ : Fin m => (ternaryPhaseProbability : Measure ternaryPhaseSupport))
  let ν := std (FullAtomSpace N i)
  letI : IsProbabilityMeasure ν := by unfold ν std; infer_instance
  let p := (physicalPrefixProductMap_preserving N hm).comp
    ((MeasurePreserving.id μ).prod (physicalPrefixGaussianTail_preserving N))
  let f := fun y => smoothPhase t (∑ j, β j * jointHybridPolynomial (physicalPrefixMask N m)
    (role j) (c j) y)
  have hf : Measurable f := by
    refine (show Continuous (smoothPhase t) from by unfold smoothPhase; fun_prop).measurable.comp ?_
    exact Finset.measurable_sum _ (fun j _ => measurable_const.mul (measurable_jointHybridPolynomial _ _ _))
  change (∫ y, f y ∂jointHybridLaw (physicalPrefixMask N m)) = _
  rw [← p.map_eq,integral_map p.aemeasurable hf.aestronglyMeasurable]
  let g := fun z : (Fin m → ternaryPhaseSupport) × (FullAtomSpace N i → ℝ) =>
    f (physicalPrefixProductMap N hm (z.1,physicalPrefixGaussianTail N z.2))
  have hg : Integrable g (μ.prod ν) :=
    (integrable_const (1:ℝ)).mono' (hf.comp p.measurable).aestronglyMeasurable
      (.of_forall fun z => (smoothPhase_norm _ _).le)
  change (∫ z, g z ∂μ.prod ν) = _
  rw [integral_prod g hg]
  simp only [g,f, physicalPrefixExperiment_polynomial]
  rfl

#print axioms physicalPrefixExpectation_eq
end Green17.PhaseHaar
