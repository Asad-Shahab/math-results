module
public import Green17.GaussianPrefixCoherence
public import Green17.PrimitiveFlattenPairing

public section
open MeasureTheory Filter WithLp
open scoped Topology BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct

variable (N : ℕ → ℕ) (hN : ∀ i, 0 < N i)
variable (c : ℕ → ∀ i, (Fin (N i) → Fin 3) → ℝ) (d : ℕ → ℕ)

theorem globalPhysicalRawRoleL2_bound (p : (ℕ × Fin 2) × Fin 3) (i : ℕ) :
    ‖globalPhysicalRawRoleL2 N hN p i‖ ≤ 1 := by
  unfold globalPhysicalRawRoleL2
  rw [LinearIsometry.norm_map]
  apply (norm_chaosL2_le _).trans
  rw [wordNorm_eq_toLp_norm]
  change Real.sqrt (Nat.factorial 1 : ℝ) *
    ‖gradeOneCoordinate (globalPhysicalSite N hN p.1.1 i,p.1.2)‖ ≤ 1
  rw [gradeOneCoordinate_norm]
  norm_num

set_option maxHeartbeats 1000000 in
/-- Joint complement limits, including raw scores, preserve the actual
polynomial identities relating every Gaussian-filled prefix to cutoff zero. -/
theorem exists_globalGaussianPrefix_coherence
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) (hGrow : Tendsto N (U : Filter ℕ) atTop)
    (hd : ∀ r i w, d r < siteModeDegree w → c r i w = 0)
    (R : ℕ → ℝ) (hR0 : ∀ r, 0 ≤ R r)
    (hR : ∀ r i, (∑ w, (c r i w)^2) ≤ (R r)^2) :
    ∃ (F : ∀ m, ℕ → PrimitiveFiniteForm U (LocalComplementSpace N m))
      (ν : ProbabilityMeasure (ℕ → ℝ))
      (Z : ℕ → ((ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ)),
      let b (m : ℕ) := fun a => physicalPadForm N U m (F m a)
      GlobalPhysicalMarginals N hN U (fun _ => ℕ) (fun m => catalogueDegrees U (FullRoleSpace N) (b m))
        (fun m => catalogueFamilies U (FullRoleSpace N) (b m)) ν ∧
      (∀ r, Z r ∈ Set.range (wickRestrictLp (globalJointCoords (globalJointTestDecode r))
        (ν : Measure (ℕ → ℝ)))) ∧
      (∀ r p, globalJointTestDecode r = .inr p → (Z r : (ℕ → ℝ) → ℝ) =ᵐ[(ν : Measure (ℕ → ℝ))]
        (fun x => x (globalPhysicalRawNum p))) ∧
      (∀ m r j, (fun x => prefixCoherenceRelation m
        (lpVectorRead (ν : Measure (ℕ → ℝ)) (fun a => Z (prefixCoherenceCode m r j a)) x))
          =ᵐ[(ν : Measure (ℕ → ℝ))] 0) ∧
      ∀ (s : Finset ℕ) (γ : ℕ → ℝ) (t : ℝ),
        Tendsto (fun i => ∫ x, smoothPhase t ((∑ r ∈ s, γ r • prefixCoherencePhysical N hN c d r i) x)
          ∂std (FullAtomSpace N i)) (U : Filter ℕ)
          (𝓝 (∫ x, smoothPhase t ((∑ r ∈ s, γ r • Z r) x) ∂(ν : Measure (ℕ → ℝ)))) := by
  classical
  let c' (r : ℕ) := c (Nat.unpair r).1
  let d' (r : ℕ) := d (Nat.unpair r).1
  let R' (r : ℕ) := R (Nat.unpair r).1
  let X := physicalComplementSliceL2 N c' physicalPrefixCoeffHead d'
  obtain ⟨F,ν,Z,hν,hS,hRaw,hW⟩ := globalComplement_jointRawPhase_limit N hN U X hU
    (physicalComplementSliceL2_graded N c' physicalPrefixCoeffHead d') (fun _ r => R' r)
    (fun m r i => physicalComplementSliceL2_bound N c' physicalPrefixCoeffHead d' R'
      (fun r => hR0 _) (fun r i => hR _ i) m r i) globalJointTestDecode
  refine ⟨F,ν,Z,hν,hS,hRaw,?_,hW⟩
  intro m r j
  let νi (i : ℕ) : ProbabilityMeasure (FullAtomSpace N i → ℝ) := ⟨std _,by unfold std; infer_instance⟩
  let f (i z : ℕ) := prefixCoherencePhysical N hN c d z i
  let E (z : ℕ) := match globalJointTestDecode z with | .inl p => R' p.2.1 | .inr _ => 1
  have hE (i z : ℕ) : ‖f i z‖ ≤ E z := by
    unfold f prefixCoherencePhysical E
    cases globalJointTestDecode z with
    | inl p =>
      change ‖complementPhysicalRole N X p.1 p.2.1 p.2.2 i‖ ≤ R' p.2.1
      unfold complementPhysicalRole
      rw [LinearIsometry.norm_map,LinearIsometry.norm_map]
      exact physicalComplementSliceL2_bound N c' physicalPrefixCoeffHead d' R'
        (fun r => hR0 _) (fun r i => hR _ i) _ _ _
    | inr p => exact globalPhysicalRawRoleL2_bound N hN p i
  apply countableVector_relation_ae (U : Filter ℕ) νi ν f Z (prefixCoherenceCode m r j) E hE
    (fun s γ => hW s γ 1) (prefixCoherenceRelation m) (continuous_prefixCoherenceRelation m)
  filter_upwards [(tendsto_atTop.1 hGrow) m] with i hi
  exact prefixCoherencePhysical_ae N hN c d m r j i hi hd

#print axioms exists_globalGaussianPrefix_coherence
end Green17.PhaseHaar
