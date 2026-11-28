module
public import Green17.GlobalComplementForms
public import Green17.PrescribedJointPrimitiveModel

public section
open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct

variable (N : ℕ → ℕ) (hN : ∀ i, 0 < N i) (U : Ultrafilter ℕ)
variable (X : ∀ m, ℕ → ∀ i, (LocalComplementSpace N m i → ℝ) →₂[std (LocalComplementSpace N m i)] ℝ)

@[expose] noncomputable def complementPhysicalRole (m r : ℕ) (j : Fin 3) (i : ℕ) :
    (FullAtomSpace N i → ℝ) →₂[std (FullAtomSpace N i)] ℝ :=
  roleGaussianPullback (ternaryRoleSite (Fin (N i)) j) (ternaryRoleSite_isometry j)
    (roleGaussianPullback (physicalComplementMatrix N m i) (physicalComplementMatrix_isometry N m i)
      (X m r i))

@[expose] def complementRoleCoordinates (m : ℕ) (j : Fin 3) : Set ℕ :=
  Set.range fun k : ℕ => ternaryMixedRoleLabel
    (Sum.inr ⟨m,k⟩ : GlobalPhysicalLabel (fun _ => ℕ)) j

/-- All cutoffs and all role-copy coefficient limits are completed in a
single Gaussian law. Each completed coefficient uses only its own local
role's complement coordinates. -/
theorem globalComplement_jointPhase_limit
    (hU : (U : Filter ℕ) ≤ atTop)
    (hX : ∀ m r, UniformlyGraded (LocalComplementSpace N m) (X m r))
    (R : ℕ → ℕ → ℝ) (hR : ∀ m r i, ‖X m r i‖ ≤ R m r)
    (q : ℕ → ℕ × ℕ × Fin 3) :
    ∃ (F : ∀ m, ℕ → PrimitiveFiniteForm U (LocalComplementSpace N m))
      (ν : ProbabilityMeasure (ℕ → ℝ))
      (Z : ℕ → ((ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ)),
      let b (m : ℕ) := fun a => physicalPadForm N U m (F m a)
      GlobalPhysicalMarginals N hN U (fun _ => ℕ) (fun m => catalogueDegrees U (FullRoleSpace N) (b m))
        (fun m => catalogueFamilies U (FullRoleSpace N) (b m)) ν ∧
      (∀ r, Z r ∈ Set.range (wickRestrictLp (complementRoleCoordinates (q r).1 (q r).2.2)
        (ν : Measure (ℕ → ℝ)))) ∧
      ∀ (s : Finset ℕ) (c : ℕ → ℝ) (t : ℝ),
        Tendsto (fun i => ∫ x, smoothPhase t
          ((∑ r ∈ s, c r • complementPhysicalRole N X (q r).1 (q r).2.1 (q r).2.2 i) x)
          ∂std (FullAtomSpace N i)) (U : Filter ℕ)
          (𝓝 (∫ x, smoothPhase t ((∑ r ∈ s, c r • Z r) x) ∂(ν : Measure (ℕ → ℝ)))) := by
  let ε (a : ℕ) := (1:ℝ)/(a+1)
  have hε (a : ℕ) : 0 < ε a := by dsimp [ε]; positivity
  have hz : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose P hP using fun m r a => primitiveApproximable_of_uniformlyGraded U
    (LocalComplementSpace N m) hU (X m r) (hX m r) (R m r) (hR m r) (ε a) (hε a)
  let F (m k : ℕ) := P m (Nat.unpair k).1 (Nat.unpair k).2
  obtain ⟨ν,hν⟩ := exists_globalComplementForms_model N hN U F
  let b (m : ℕ) := fun a => physicalPadForm N U m (F m a)
  let d (m : ℕ) := catalogueDegrees U (FullRoleSpace N) (b m)
  let B (m : ℕ) := catalogueFamilies U (FullRoleSpace N) (b m)
  let D := globalPhysicalDegree (fun _ => ℕ) d
  let A := globalPhysicalFamily N hN (fun _ => ℕ) d B
  let hD := globalPhysicalDegree_pos (fun _ => ℕ) d (fun m => catalogueDegrees_pos U _ _)
  have hB (k : GlobalPhysicalLabel (fun _ => ℕ)) :
      gradeClass _ U (D k) (A k) ∈ rolePrimitiveSpace (fun i => Fin (N i)) U (D k) := by
    rcases k with ⟨r,k⟩ | ⟨m,k⟩
    · exact physicalRawPrimitive_primitive _ U _ k
    · exact catalogueFamilies_primitive U _ _ _
  let G := ternaryMixedRoleDegree D
  let W := ternaryMixedRoleCatalogue (fun i => Fin (N i)) D A
  have hG := dependentCatalogue_pos (D ∘ (Prod.fst : GlobalPhysicalLabel (fun _ => ℕ) × Fin 3 → _))
    (fun k => hD k.1)
  have hW := dependentCatalogue_primitive (FullAtomSpace N) U (D ∘ (Prod.fst : GlobalPhysicalLabel (fun _ => ℕ) × Fin 3 → _))
    (ternaryMixedRoleFamily (fun i => Fin (N i)) D A)
    (fun k => ternaryRoleImage_primitive _ U (D k.1) k.2 (A k.1) (hB k.1))
  let M (r a : ℕ) :=
    globalComplementExpression N U F (q r).1 (Nat.pair (q r).2.1 a) (q r).2.2
  let T (r i : ℕ) := complementPhysicalRole N X (q r).1 (q r).2.1 (q r).2.2 i
  have hM (r a : ℕ) (j : (M r a).J) : (M r a).idx j ∈ complementRoleCoordinates (q r).1 (q r).2.2 :=
    ⟨_,rfl⟩
  have hC (r a : ℕ) : ∀ᶠ i in (U : Filter ℕ),
      dist ((M r a).physical (FullAtomSpace N) G W i) (T r i) ≤ ε a := by
    filter_upwards [hP (q r).1 (q r).2.1 a] with i hi
    change dist ((globalComplementExpression N U F (q r).1 (Nat.pair (q r).2.1 a) (q r).2.2).physical
      (FullAtomSpace N) G W i) (T r i) ≤ _
    rw [globalComplementExpression_physical N hN U F]
    unfold T complementPhysicalRole
    rw [(roleGaussianPullback _ (ternaryRoleSite_isometry (q r).2.2)).isometry.dist_eq,
      (roleGaussianPullback _ (physicalComplementMatrix_isometry N (q r).1 i)).isometry.dist_eq]
    simpa only [F,Nat.unpair_pair] using hi
  obtain ⟨Z,hZ,hZ'⟩ := prescribed_graded_joint_phase_model U (FullAtomSpace N) T G W hG hW ν hν
    M (fun r => complementRoleCoordinates (q r).1 (q r).2.2) hM ε hz hC
  exact ⟨F,ν,Z,hν,hZ,hZ'⟩

#print axioms globalComplement_jointPhase_limit
end Green17.PhaseHaar
