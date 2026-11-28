module
public import Green17.TernaryProjectedFloor

public section
open Filter MeasureTheory ProbabilityTheory Matrix WithLp
open scoped MatrixOrder Topology
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable {K : Type} [Encodable K]
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ)
variable (D : K → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
variable (v : ∀ d, ℕ → GradeLimit (fun i => S i × Fin 2) U d) (m : ℕ → ℕ → ℕ)
variable (R : RoleProjectionData S U D A v m)
variable {J : Type} [Fintype J] [DecidableEq J]

/-- The actual finite prefix in the one countable role law is a shared
full-support random draw plus a residual that hits all zero neighborhoods. -/
theorem RoleProjectedCatalogue_headLaw (ν : ProbabilityMeasure (ℕ → ℝ))
    (hν : RoleProjectedMarginals S U D A v m R ν) (n b : ℕ)
    (f : J ↪ RoleProjectedHead S U D A v m R n) (hb : ∀ j, (f j).1.val ≤ b) :
    ∃ μ : Measure (EuclideanSpace ℝ J), ∃ ρ : Measure (EuclideanSpace ℝ (Fin 3 × J)),
      IsProbabilityMeasure ρ ∧ μ.IsOpenPosMeasure ∧ (∀ O : Set (EuclideanSpace ℝ (Fin 3 × J)), O ∈ 𝓝 0 → 0 < ρ O) ∧
      (μ.prod ρ).map (fun q => Green17.GaussianPrefix.repeatMap q.1 + q.2) =
        (ν.map (fun x => toLp 2 (fun p : Fin 3 × J =>
          x (ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A v m R n (f p.2)) p.1))) :
            Measure (EuclideanSpace ℝ (Fin 3 × J))) := by
  let idx (p : Fin 3 × J) := ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A v m R n (f p.2)) p.1
  change ∃ μ : Measure (EuclideanSpace ℝ J), ∃ ρ : Measure (EuclideanSpace ℝ (Fin 3 × J)),
      IsProbabilityMeasure ρ ∧ μ.IsOpenPosMeasure ∧ (∀ O : Set (EuclideanSpace ℝ (Fin 3 × J)), O ∈ 𝓝 0 → 0 < ρ O) ∧
      (μ.prod ρ).map (fun q => Green17.GaussianPrefix.repeatMap q.1 + q.2) =
        (ν.map (fun x => toLp 2 (fun p => x (idx p))) : Measure (EuclideanSpace ℝ (Fin 3 × J)))
  rw [hν (Fin 3 × J) idx]
  have hc : 0 < (1/2 : ℝ)^b := by positivity
  have hfloor := RoleProjectedCatalogue_finiteHeadFloor S U D A v m R n b f hb
  let C : Matrix (Fin 3 × J) (Fin 3 × J) ℝ :=
    Matrix.of (primitiveListCovariance _ U
      ((ternaryMixedRoleDegree (RoleProjectedLabel.degree S U D A v m R)) ∘ idx)
      (fun p => ternaryMixedRoleCatalogue S (RoleProjectedLabel.degree S U D A v m R)
        (RoleProjectedLabel.family S U D A v m R) (idx p)))
  refine ⟨Green17.GaussianPrefix.commonDraw ((1/2 : ℝ)^b),
    multivariateGaussian 0 (C - Green17.GaussianPrefix.commonCov ((1/2 : ℝ)^b)), inferInstance,
    Green17.GaussianPrefix.commonDraw_open_pos _ hc, ?_, ?_⟩
  · exact fun _ hO => Green17.GaussianPrefix.multivariateGaussian_zero_neighborhood_pos _ hO
  · exact Green17.GaussianPrefix.common_residual_split _ hc.le _ hfloor

/-- Any open neighborhood of a repeated point is hit by the actual prefix law. -/
theorem RoleProjectedCatalogue_headLaw_positive (ν : ProbabilityMeasure (ℕ → ℝ))
    (hν : RoleProjectedMarginals S U D A v m R ν) (n b : ℕ)
    (f : J ↪ RoleProjectedHead S U D A v m R n) (hb : ∀ j, (f j).1.val ≤ b)
    (O : Set (EuclideanSpace ℝ (Fin 3 × J))) (hO : IsOpen O)
    (z : EuclideanSpace ℝ J) (hz : Green17.GaussianPrefix.repeatMap z ∈ O) :
    0 < (ν.map (fun x => toLp 2 (fun p : Fin 3 × J =>
          x (ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A v m R n (f p.2)) p.1))) :
            Measure (EuclideanSpace ℝ (Fin 3 × J))) O := by
  obtain ⟨μ,ρ,hprob,hμ,hρ,he⟩ := RoleProjectedCatalogue_headLaw S U D A v m R ν hν n b f hb
  rw [← he]
  let T (q : EuclideanSpace ℝ J × EuclideanSpace ℝ (Fin 3 × J)) :=
    Green17.GaussianPrefix.repeatMap q.1 + q.2
  have hT : Continuous T := (Green17.GaussianPrefix.repeatMap.continuous.comp continuous_fst).add continuous_snd
  have h : T ⁻¹' O ∈ 𝓝 (z,0) :=
    (hO.preimage hT).mem_nhds (by simpa [T] using hz)
  obtain ⟨V,W,hV,hVz,hW,hW0,hVW⟩ := mem_nhds_prod_iff'.mp h
  have hpp : 0 < (μ.prod ρ) (V ×ˢ W) := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos (hV.measure_pos μ ⟨z,hVz⟩).ne' (hρ W (hW.mem_nhds hW0)).ne'
  rw [Measure.map_apply hT.measurable hO.measurableSet]
  exact hpp.trans_le (measure_mono hVW)

#print axioms RoleProjectedCatalogue_headLaw_positive
#print axioms RoleProjectedCatalogue_headLaw
end Green17.PhaseHaar
