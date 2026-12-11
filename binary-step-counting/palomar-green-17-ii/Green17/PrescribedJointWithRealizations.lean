module
public import Green17.AmbientWickSupport

public section
open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos
open HermiteProduct

variable (U : Ultrafilter ℕ) (ιn : ℕ → Type*) [∀ i, Fintype (ιn i)] [∀ i, DecidableEq (ιn i)]

/-- Joint completion of prescribed finite expressions keeps each feature on
its own specified subset of the common Gaussian catalogue. -/
theorem prescribed_graded_joint_phase_model_with_realizations
    (X : ℕ → ∀ i, (ιn i → ℝ) →₂[std (ιn i)] ℝ)
    (D : ℕ → ℕ) (B : ∀ j, GradeFamilies ιn (D j)) (hD : ∀ j, 0 < D j)
    (hB : ∀ j, gradeClass ιn U (D j) (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιn U (D j)))ᗮ)
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : AmbientMarginals ιn U D B ν)
    (M : ℕ → ℕ → AmbientWickExpression) (S : ℕ → Set ℕ)
    (hM : ∀ r n j, (M r n).idx j ∈ S r)
    (ε : ℕ → ℝ) (hz : Tendsto ε atTop (𝓝 0))
    (hclose : ∀ r n, ∀ᶠ i in (U : Filter ℕ), dist ((M r n).physical ιn D B i) (X r i) ≤ ε n) :
    ∃ (V : ℕ → ((ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ)),
      (∀ r, V r ∈ Set.range (wickRestrictLp (S r) (ν : Measure (ℕ → ℝ)))) ∧
      (∃ v : ℕ → ℕ → ((ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ),
        (∀ r a, (v r a : (ℕ → ℝ) → ℝ) =ᵐ[(ν : Measure (ℕ → ℝ))]
          (M r a).eval ιn U D B) ∧ ∀ r, Tendsto (v r) atTop (𝓝 (V r))) ∧
      ∀ (s : Finset ℕ) (c : ℕ → ℝ) (t : ℝ),
        Tendsto (fun i => ∫ x, smoothPhase t ((∑ r ∈ s, c r • X r i) x) ∂std (ιn i))
          (U : Filter ℕ) (𝓝 (∫ x, smoothPhase t ((∑ r ∈ s, c r • V r) x) ∂(ν : Measure (ℕ → ℝ)))) := by
  choose V hVdata hphase using fun r =>
    ambient_wick_completion_controlled ιn U D hD B hB ν hν (X r) (M r) ε hz (hclose r)
  choose v hv hV hvdist using hVdata
  refine ⟨V, ?_, ⟨v,hv,hV⟩, fun s c t => ?_⟩
  · intro r
    exact ambientWickCompletion_mem_restrictLp_range ιn U D B (ν : Measure (ℕ → ℝ))
      (S r) (M r) (hM r) (v r) (V r) (hv r) (hV r)
  · choose P hP hPv using fun n => ambient_expression_realize_sum U ιn D B ν s c (fun r => M r n)
      (fun r => v r n) (fun r => hv r n)
    let δ n := (∑ r ∈ s, ‖c r‖) * ε n
    have hδ : Tendsto δ atTop (𝓝 0) := by simpa only [δ,mul_zero] using hz.const_mul (∑ r ∈ s, ‖c r‖)
    have hPclose (n : ℕ) :
        ∀ᶠ i in (U : Filter ℕ), dist ((P n).physical ιn D B i) (∑ r ∈ s, c r • X r i) ≤ δ n := by
      have hall := (eventually_all_finset s).mpr (fun r _ => hclose r n)
      filter_upwards [hall] with i hi
      rw [hP,dist_eq_norm,← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      change _ ≤ (∑ r ∈ s, ‖c r‖) * ε n
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro r hr
      rw [← smul_sub,norm_smul]
      exact mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hi r hr) (norm_nonneg _)
    obtain ⟨W,⟨w,hw,hwlim,_⟩,hW⟩ := ambient_wick_completion_controlled ιn U D hD B hB ν hν
      (fun i => ∑ r ∈ s, c r • X r i) P δ hδ hPclose
    have hsame (n : ℕ) : w n = ∑ r ∈ s, c r • v r n :=
      Lp.ext ((hw n).trans (hPv n).symm)
    have hsum : Tendsto (fun n => ∑ r ∈ s, c r • v r n) atTop (𝓝 (∑ r ∈ s, c r • V r)) :=
      tendsto_finsetSum _ (fun r _ => (hV r).const_smul (c r))
    have hWV : W = ∑ r ∈ s,c r • V r := tendsto_nhds_unique hwlim (by rw [funext hsame]; exact hsum)
    rw [hWV] at hW
    exact hW t

#print axioms prescribed_graded_joint_phase_model_with_realizations
end Green17.SymmetricChaos
