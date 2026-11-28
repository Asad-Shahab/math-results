module
public import Green17.CascadeMarkedReadout
public import Green17.CharacteristicTerminalContradiction

public section
open Filter MeasureTheory Set
open scoped Topology BigOperators
namespace Green17.PhaseHaar
open Green17 CharacteristicRefinement CharacteristicModel

variable (N : ℕ → ℕ) (U : Ultrafilter ℕ)
variable (mark : ∀ i, TWord (N i) → Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
variable (base : CharacteristicLevel N)
local notation "J" => CascadeWitnessIndex U N mark ε hε base
local notation "L" => characteristicCascade U N mark ε hε base
local notation "W" => modifiedCascadeWitness N U mark ε hε base

abbrev MarkedCascadeLimit (α : Type*) := Fin 3 → ((α → ℂ) × Bool)

@[expose] noncomputable def cascadeLimitMarginal
    (ξ : ProbabilityMeasure (MarkedCascadeLimit J)) :
    ProbabilityMeasure ((J → ℂ) × Bool) := ξ.map (fun z => z 0)

theorem cascadeLimit_role_eq (ξ : ProbabilityMeasure (MarkedCascadeLimit J))
    (hξ : Tendsto (fun n => tripleEmpiricalProbability (fun w => (W n w,mark n w)))
      (U : Filter ℕ) (𝓝 ξ)) (a : Fin 3) :
    ξ.map (fun z => z a) = cascadeLimitMarginal N U mark ε hε base ξ := by
  have H (j : Fin 3) := (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hξ
      (continuous_apply j)).congr'
    (.of_forall fun n => tripleEmpiricalProbability_role (fun w => (W n w,mark n w)) j)
  exact tendsto_nhds_unique (H a) (H 0)

theorem cascadeLimit_marginal_tendsto (ξ : ProbabilityMeasure (MarkedCascadeLimit J))
    (hξ : Tendsto (fun n => tripleEmpiricalProbability (fun w => (W n w,mark n w)))
      (U : Filter ℕ) (𝓝 ξ)) :
    Tendsto (fun n => empiricalProbability (tensorWordMass ternaryNoiseWeight)
      (ternaryWordMass_mem (N n)).1 (ternaryWordMass_mem (N n)).2 (fun w => (W n w,mark n w)))
      (U : Filter ℕ) (𝓝 (cascadeLimitMarginal N U mark ε hε base ξ)) :=
  (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hξ (continuous_apply 0)).congr'
    (.of_forall fun n => tripleEmpiricalProbability_role (fun w => (W n w,mark n w)) 0)

set_option maxHeartbeats 900000 in
/-- Counting closure for the actual marked witness law. The only model-specific
probability input is the same-set hitting assertion for the unmarked law. -/
theorem cascadePositive_of_unmarked_hitting
    (b : base.Cells) (hb : ∀ n w, base.label n w = b)
    (hzero : Tendsto ε atTop (𝓝 0))
    (ξ : ProbabilityMeasure (MarkedCascadeLimit J))
    (hξ : Tendsto (fun n => tripleEmpiricalProbability (fun w => (W n w,mark n w)))
      (U : Filter ℕ) (𝓝 ξ))
    (c : ℂ) (hc : Tendsto (fun i => selfTernaryCorr (fun x : TWord (N i) => if mark i x then 1 else 0))
      (U : Filter ℕ) (𝓝 c))
    (hHit : ∀ Q : Set (J → ℂ), MeasurableSet Q →
      0 < ((cascadeLimitMarginal N U mark ε hε base ξ : Measure ((J → ℂ) × Bool)).map Prod.fst) Q →
      0 < (ξ : Measure (MarkedCascadeLimit J)) {z : MarkedCascadeLimit J | ∀ j, (z j).1 ∈ Q})
    (hpos : 0 < (cascadeLimitMarginal N U mark ε hε base ξ : Measure ((J → ℂ) × Bool)).real (Prod.snd ⁻¹' ({true} : Set Bool))) :
    0 < c.re := by
  classical
  let Ω := (J → ℂ) × Bool
  let μ := cascadeLimitMarginal N U mark ε hε base ξ
  let Y (k : ℕ) := (L (k+1)).Cells
  letI (k : ℕ) : Fintype (Y k) := inferInstanceAs (Fintype ((L (k+1)).Cells))
  letI (k : ℕ) : MeasurableSpace (Y k) := ⊤
  letI (k : ℕ) : MeasurableSingletonClass (Y k) := ⟨fun _ => trivial⟩
  let a (k : ℕ) (v : J → ℂ) : Y k := cascadeEvaluate U N mark ε hε base b v (k+1)
  let p (k : ℕ) : Y (k+1) → Y k := characteristicCascadeProject U N mark ε hε base (k+1)
  have hReg (k : ℕ) (y : Y k) := cascadeEvaluate_cell_regular_of_joint U N mark ε hε base μ
    (fun _ : Ω => b) (fun j z => z.1 j)
    (fun b' => by by_cases e : b = b' <;> simp [e])
    (fun j => (continuous_apply j).comp continuous_fst)
    (fun n w => (W n w,mark n w)) (cascadeLimit_marginal_tendsto N U mark ε hε base ξ hξ)
    (fun j => (modifiedCascadeWitness_eventually N U mark ε hε base j).mono (fun _ h => funext h)) (k+1) y
  have ha (k : ℕ) : Measurable (a k) := by
    intro s hs
    let e : (J → ℂ) → Ω := fun v => (v,false)
    have he : Measurable e := measurable_id.prodMk measurable_const
    have H (y : Y k) : MeasurableSet {v | a k v = y} := he (hReg k y).1
    have hE : a k ⁻¹' s = ⋃ y : s, {v | a k v = y.val} := by
      ext v
      simp only [mem_preimage,mem_iUnion,mem_ofPred_eq]
      exact ⟨fun h => ⟨⟨a k v,h⟩,rfl⟩,fun ⟨y,h⟩ => h.symm ▸ y.property⟩
    rw [hE]
    exact MeasurableSet.iUnion fun y => H y.val
  have hRole (a : Fin 3) : (ξ : Measure (Fin 3 → Ω)).map (fun z => z a) = (μ : Measure Ω) :=
    congrArg ProbabilityMeasure.toMeasure (cascadeLimit_role_eq N U mark ε hε base ξ hξ a)
  refine characteristicCascade_ne_zero_of_marked_terminal U N mark ε hε hzero base c hc
    (μ : Measure Ω) (ξ : Measure (Fin 3 → Ω)) hRole a ha p
    (fun _ => measurable_of_finite _) (fun k v => cascadeEvaluate_coherent U N mark ε hε base b v (k+1))
    hHit hpos ?_
  intro k
  exact levelApproximation_of_joint_marked mark (L (k+1)) W (a k) (ha k)
    ((modifiedCascadeLabel_eventually N U mark ε hε base (k+1)).mono (fun n h w => by
      simpa only [hb] using h w)) μ ξ hξ
    (cascadeLimit_role_eq N U mark ε hε base ξ hξ) (fun y => (hReg k y).2)

#print axioms cascadePositive_of_unmarked_hitting
end Green17.PhaseHaar
