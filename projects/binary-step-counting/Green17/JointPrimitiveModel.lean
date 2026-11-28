module
public import Green17.PrimitiveGradedApproximation
public import Green17.AmbientWickExpressionLinear

public section
open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology
namespace Green17.SymmetricChaos
open HermiteProduct

variable (U : Ultrafilter ℕ) (ιn : ℕ → Type*) [∀ i, Fintype (ιn i)] [∀ i, DecidableEq (ιn i)]
variable (D : ℕ → ℕ) (B : ∀ j, GradeFamilies ιn (D j))
variable (ν : ProbabilityMeasure (ℕ → ℝ))

theorem ambient_expression_realize_sum
    (s : Finset ℕ) (c : ℕ → ℝ) (E : ℕ → AmbientWickExpression)
    (v : ℕ → ((ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ))
    (hv : ∀ j, (v j : (ℕ → ℝ) → ℝ) =ᵐ[(ν : Measure (ℕ → ℝ))] (E j).eval ιn U D B) :
    ∃ F : AmbientWickExpression,
      (∀ i, F.physical ιn D B i = ∑ j ∈ s, c j • (E j).physical ιn D B i) ∧
      ((∑ j ∈ s, c j • v j : (ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ) : (ℕ → ℝ) → ℝ)
        =ᵐ[(ν : Measure (ℕ → ℝ))] F.eval ιn U D B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨.zero,fun i => by simp [AmbientWickExpression.zero_physical],?_⟩
    simp only [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℝ 2 (ν : Measure (ℕ → ℝ))] with x hx
    rw [AmbientWickExpression.zero_eval]
    exact hx
  | @insert j s hj ih =>
    obtain ⟨F,hp,hf⟩ := ih
    let a := (E j).scale (c j)
    refine ⟨a.add F,fun i => by
      rw [AmbientWickExpression.add_physical,AmbientWickExpression.scale_physical,hp,Finset.sum_insert hj],?_⟩
    rw [Finset.sum_insert hj]
    filter_upwards [Lp.coeFn_add (c j • v j) (∑ k ∈ s,c k • v k),
      Lp.coeFn_smul (c j) (v j),hv j,hf] with x h1 h2 h3 h4
    rw [h1]
    change (c j • v j) x + (∑ k ∈ s,c k • v k) x = (a.add F).eval ιn U D B x
    rw [h2]
    change c j * v j x + (∑ k ∈ s,c k • v k) x = (a.add F).eval ιn U D B x
    rw [h3,h4,AmbientWickExpression.add_eval,AmbientWickExpression.scale_eval]

/-- One Gaussian primitive model realizes every feature of a countable
uniformly-graded catalogue and all their finite joint phase tests.
Degree and norm bounds can depend on the feature. -/
theorem countable_graded_joint_phase_model (hU : (U : Filter ℕ) ≤ atTop)
    (X : ℕ → ∀ i, (ιn i → ℝ) →₂[std (ιn i)] ℝ)
    (hX : ∀ r, UniformlyGraded ιn (X r)) (R : ℕ → ℝ) (hR : ∀ r i, ‖X r i‖ ≤ R r) :
    ∃ (D : ℕ → ℕ) (B : ∀ j, GradeFamilies ιn (D j))
      (ν : ProbabilityMeasure (ℕ → ℝ))
      (V : ℕ → ((ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ)),
      AmbientMarginals ιn U D B ν ∧
      ∀ (s : Finset ℕ) (c : ℕ → ℝ) (t : ℝ),
        Tendsto (fun i => ∫ x, smoothPhase t ((∑ r ∈ s, c r • X r i) x) ∂std (ιn i))
          (U : Filter ℕ) (𝓝 (∫ x, smoothPhase t ((∑ r ∈ s, c r • V r) x) ∂(ν : Measure (ℕ → ℝ)))) := by
  let ε (n : ℕ) := (1:ℝ) / (n+1)
  have hpos (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hz : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose F hF using fun r n => primitiveApproximable_of_uniformlyGraded U ιn hU (X r) (hX r) (R r) (hR r) (ε n) (hpos n)
  let C (k : ℕ) := F (Nat.unpair k).1 (Nat.unpair k).2
  obtain ⟨D,B,E,hD,hB,hE⟩ := exists_primitiveCatalogue U ιn C
  obtain ⟨ν,_,hν⟩ := exists_countable_primitive_model ιn U D hD B hB
  let M (r n : ℕ) := E (Nat.pair r n)
  have hclose (r n : ℕ) :
      ∀ᶠ i in (U : Filter ℕ), dist ((M r n).physical ιn D B i) (X r i) ≤ ε n := by
    simpa only [M,hE,C,Nat.unpair_pair] using hF r n
  choose V hVdata hphase using fun r =>
    ambient_wick_completion_controlled ιn U D hD B hB ν hν (X r) (M r) ε hz (hclose r)
  choose v hv hV hvdist using hVdata
  refine ⟨D,B,ν,V,hν,fun s c t => ?_⟩
  choose P hP hPv using fun n => ambient_expression_realize_sum U ιn D B ν s c (fun r => M r n)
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

#print axioms countable_graded_joint_phase_model
end Green17.SymmetricChaos
