module
public import Green17.TernaryProjectedHeadLaw
public import Green17.PhaseGaussianPrefix
public import Green17.RawPrefixHitting

public section
open Filter MeasureTheory ProbabilityTheory Matrix WithLp
open scoped MatrixOrder Topology ENNReal
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.PrefixHitting Green17.GaussianPrefix

variable {K : Type} [Encodable K]
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ)
variable (D : K → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
variable (v : ∀ d, ℕ → GradeLimit (fun i => S i × Fin 2) U d) (m : ℕ → ℕ → ℕ)
variable (R : RoleProjectionData S U D A v m)
variable {J : Type} [Fintype J] [DecidableEq J]

@[expose] noncomputable def projectedFiniteHead (n : ℕ) (f : J ↪ RoleProjectedHead S U D A v m R n)
    (x : ℕ → ℝ) : EuclideanSpace ℝ (Fin 3 × J) :=
  toLp 2 (fun p => x (ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A v m R n (f p.2)) p.1))

/-- The actual finite Euclidean prefix remains jointly independent of all
projected tail coordinates in the same law. -/
theorem RoleProjectedCatalogue_finiteHead_independent
    (hU : (U : Filter ℕ) ≤ atTop)
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : RoleProjectedMarginals S U D A v m R ν)
    (n : ℕ) (f : J ↪ RoleProjectedHead S U D A v m R n) :
    IndepFun (projectedFiniteHead S U D A v m R n f)
      (fun (x : ℕ → ℝ) (z : K × Fin 3) =>
        x (ternaryMixedRoleLabel (RoleProjectedLabel.pend S U D A v m R n z.1) z.2))
      (ν : Measure (ℕ → ℝ)) := by
  let Q (x : RoleProjectedHead S U D A v m R n × Fin 3 → ℝ) :=
    toLp 2 (fun z : Fin 3 × J => x (f z.2,z.1))
  have hQ : Continuous Q := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun _ => continuous_apply _)
  exact (RoleProjectedCatalogue_independent S U hU D A v m R ν hν n).comp hQ.measurable measurable_id

#print axioms RoleProjectedCatalogue_finiteHead_independent

variable {G L B : Type*} [AddCommGroup G] [Countable G] [AddCommGroup B]

/-- Same-set hitting for measurable sections of the actual finite phase,
Gaussian prefix and raw ternary product. -/
theorem RoleProjectedCatalogue_phaseRaw_sameSet (ν : ProbabilityMeasure (ℕ → ℝ))
    (hν : RoleProjectedMarginals S U D A v m R ν) (n b a : ℕ)
    (f : J ↪ RoleProjectedHead S U D A v m R n) (hb : ∀ j, (f j).1.val ≤ b)
    (F : G →+ (L → B)) (hF : Function.Injective F)
    (P : Set (Fin 3 → L)) (hP : ∀ s, (fun _ => s) ∈ P)
    (β : Measure (Fin a → Fin 3)) [SFinite β]
    (W : Set ((phaseDual (⊥ : AddSubgroup G) × EuclideanSpace ℝ J) × (Fin a → Fin 3)))
    (hW : MeasurableSet W)
    (hpos : 0 < (((phaseHaar (⊥ : AddSubgroup G)).prod (stdGaussian (EuclideanSpace ℝ J))).prod β) W) :
    0 < ((((phaseHaar (phaseResonance F P)).map (allPhaseRoles F P)).prod
      (((ν : Measure (ℕ → ℝ)).map (projectedFiniteHead S U D A v m R n f)).map
        allGaussianRoles)).prod
        (Measure.pi (fun _ : Fin a => (ternaryPhaseProbability : Measure ternaryPhaseSupport))))
      {q | ((q.1.1.1,q.1.2.1), fun i => (q.2 i).val 0) ∈ W ∧
        ((q.1.1.2.1,q.1.2.2.1), fun i => (q.2 i).val 1) ∈ W ∧
        ((q.1.1.2.2,q.1.2.2.2), fun i => (q.2 i).val 2) ∈ W} := by
  let γ := phaseHaar (⊥ : AddSubgroup G)
  let c : ℝ := (1/2)^b
  let idx (p : Fin 3 × J) := ternaryMixedRoleLabel
    (RoleProjectedLabel.head S U D A v m R n (f p.2)) p.1
  let C : Matrix (Fin 3 × J) (Fin 3 × J) ℝ :=
    Matrix.of (primitiveListCovariance _ U
      (ternaryMixedRoleDegree (RoleProjectedLabel.degree S U D A v m R) ∘ idx)
      (fun j => ternaryMixedRoleCatalogue S (RoleProjectedLabel.degree S U D A v m R)
        (RoleProjectedLabel.family S U D A v m R) (idx j)))
  have hc : 0 < c := by dsimp [c]; positivity
  have hC : (C - commonCov c).PosSemidef :=
    RoleProjectedCatalogue_finiteHeadFloor S U D A v m R n b f hb
  have hm : (ν : Measure (ℕ → ℝ)).map (projectedFiniteHead S U D A v m R n f) =
      multivariateGaussian 0 C := hν (Fin 3 × J) idx
  have := commonDraw_isProbability (ι := J) c
  have hac : (stdGaussian (EuclideanSpace ℝ J)) ≪ commonDraw c :=
    stdGaussian_euclidean_ac_volume.1.trans (commonDraw_ac_volume c hc).2
  rw [hm]
  let X (j : Fin 3) (q : (phaseDual (⊥ : AddSubgroup G) × phaseDual (⊥ : AddSubgroup G)
      × phaseDual (⊥ : AddSubgroup G)) ×
      (EuclideanSpace ℝ J × EuclideanSpace ℝ J × EuclideanSpace ℝ J)) :=
    if j = 0 then (q.1.1,q.2.1) else if j = 1 then (q.1.2.1,q.2.2.1) else (q.1.2.2,q.2.2.2)
  have hall (p : Fin 3 → Prop) : (∀ j, p j) ↔ p 0 ∧ p 1 ∧ p 2 := by
    refine ⟨fun h => ⟨h 0,h 1,h 2⟩,?_⟩
    intro h j
    fin_cases j
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  let Y (j : Fin 3) (q : Fin a → ternaryPhaseSupport) := fun i => (q i).val j
  have hX (V : Set _) (hV : MeasurableSet V) (hp : 0 < (γ.prod (stdGaussian (EuclideanSpace ℝ J))) V) :
      0 < (((phaseHaar (phaseResonance F P)).map (allPhaseRoles F P)).prod
        ((multivariateGaussian 0 C).map allGaussianRoles)) {q | ∀ j, X j q ∈ V} := by
    have hpos' : 0 < (γ.prod (commonDraw c)) V := by
      by_contra! hz
      exact hp.ne' ((Measure.AbsolutelyContinuous.rfl.prod hac) (nonpos_iff_eq_zero.mp hz))
    have h := phase_gaussian_sameSet F hF P hP c hc C hC V hV hpos'
    simpa [hall,X] using h
  have hY (w : Fin a → Fin 3) :
      0 < (Measure.pi (fun _ : Fin a => (ternaryPhaseProbability : Measure ternaryPhaseSupport)))
        {q | ∀ j, Y j q = w} := by
    rw [show _ = (1/6 : ℝ≥0∞)^a from ternaryRawPrefix_diagonal_mass a w]
    exact pos_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num : (1/6 : ℝ≥0∞) ≠ 0))
  simpa [hall,X,Y] using
    (sameSetHit_prod_discreteDiagonal _ β _ _ X Y hX hY W hW hpos)

#print axioms RoleProjectedCatalogue_phaseRaw_sameSet
end Green17.PhaseHaar
