module
public import Green17.GaussianRoleMoments
public import Green17.RoleHybridFourthMoment
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

public section
open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17

abbrev JointHybridBlock : Bool → Type
  | false => ternaryPhaseSupport
  | true => EuclideanSpace ℝ ternaryPhaseSupport

instance jointHybridBlockMeasurable : (b : Bool) → MeasurableSpace (JointHybridBlock b)
  | false => inferInstanceAs (MeasurableSpace ternaryPhaseSupport)
  | true => inferInstanceAs (MeasurableSpace (EuclideanSpace ℝ ternaryPhaseSupport))

@[expose] noncomputable def jointHybridBlockMeasure (b : Bool) : Measure (JointHybridBlock b) :=
  match b with
  | false => (ternaryPhaseProbability : Measure ternaryPhaseSupport)
  | true => stdGaussian (EuclideanSpace ℝ ternaryPhaseSupport)

instance jointHybridBlockProbability (b : Bool) : IsProbabilityMeasure (jointHybridBlockMeasure b) := by
  cases b
  · exact inferInstanceAs (IsProbabilityMeasure (ternaryPhaseProbability : Measure ternaryPhaseSupport))
  · exact inferInstanceAs (IsProbabilityMeasure (stdGaussian (EuclideanSpace ℝ ternaryPhaseSupport)))

@[expose] noncomputable def jointHybridRole (b : Bool) (j : Fin 3) :
    JointHybridBlock b → RoleHybridSite b :=
  match b with
  | false => fun x => x.val j
  | true => fun x => MeasurableEquiv.finTwoArrow
    (matrixEuclideanMap (ternaryRoleGaussianMatrix j)ᵀ x).ofLp

theorem measurable_jointHybridRole (b : Bool) (j : Fin 3) : Measurable (jointHybridRole b j) := by
  cases b
  · exact measurable_of_finite _
  · change Measurable (fun x : EuclideanSpace ℝ ternaryPhaseSupport =>
      MeasurableEquiv.finTwoArrow (matrixEuclideanMap (ternaryRoleGaussianMatrix j)ᵀ x).ofLp)
    fun_prop

theorem ternaryRoleMeasure_atom (a : Fin 3) :
    ternaryRoleMeasure.real {a} = ternaryNoiseWeight a := by
  simp [ternaryRoleMeasure, Measure.real, ternaryNoiseWeight]

theorem ternaryPhase_role_marginal (j : Fin 3) :
    (ternaryPhaseProbability : Measure ternaryPhaseSupport).map (fun x => x.val j) =
      ternaryRoleMeasure := by
  apply MeasureTheory.ext_iff_measureReal_singleton.mpr
  intro a
  rw [ternaryRoleMeasure_atom, map_measureReal_apply (measurable_of_finite _) (measurableSet_singleton _)]
  let s := Finset.univ.filter (fun x : ternaryPhaseSupport => x.val j = a)
  have hs : (s : Set ternaryPhaseSupport) = (fun x : ternaryPhaseSupport => x.val j) ⁻¹' {a} := by
    ext x
    simp [s]
  rw [← hs, ← sum_measureReal_singleton]
  simpa only [s, Finset.sum_filter] using ternaryPhaseProbability_uniform_role j a

theorem jointHybrid_role_marginal (b : Bool) (j : Fin 3) :
    (jointHybridBlockMeasure b).map (jointHybridRole b j) = roleHybridSiteMeasure b := by
  cases b
  · exact ternaryPhase_role_marginal j
  · exact ternaryGaussian_role_pair_marginal j

/-- Entire hybrid rows really are products of the checked mixed marginals,
even though the three rows are correlated with one another. -/
theorem jointHybrid_role_row_marginal {n : ℕ} (b : Fin n → Bool) (j : Fin 3) :
    (Measure.pi (fun i => jointHybridBlockMeasure (b i))).map
      (fun x i => jointHybridRole (b i) j (x i)) =
        Measure.pi (fun i => roleHybridSiteMeasure (b i)) := by
  rw [Measure.pi_map_pi (fun i => (measurable_jointHybridRole (b i) j).aemeasurable)]
  simp_rw [jointHybrid_role_marginal]

theorem measurePreserving_jointHybridRoleRow {n : ℕ} (b : Fin n → Bool) (j : Fin 3) :
    MeasurePreserving (fun x i => jointHybridRole (b i) j (x i))
      (Measure.pi (fun i => jointHybridBlockMeasure (b i)))
      (Measure.pi (fun i => roleHybridSiteMeasure (b i))) := by
  refine ⟨Measurable.of_eval (fun i => (measurable_jointHybridRole (b i) j).comp
    (measurable_pi_apply i)), jointHybrid_role_row_marginal b j⟩

#print axioms jointHybrid_role_row_marginal
end Green17.PhaseHaar
