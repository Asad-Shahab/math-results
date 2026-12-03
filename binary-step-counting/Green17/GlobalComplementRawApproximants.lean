module
public import Green17.GlobalComplementRawLimits

public section
open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct
variable (N : ℕ → ℕ) (hN : ∀ i, 0 < N i) (U : Ultrafilter ℕ)
variable (X : ∀ m, ℕ → ∀ i, (LocalComplementSpace N m i → ℝ) →₂[std (LocalComplementSpace N m i)] ℝ)
set_option maxHeartbeats 1000000 in
/-- All cutoffs and all role-copy coefficient limits are completed in a
single Gaussian law. Each completed coefficient uses only its own local
role's complement coordinates. -/
theorem globalComplement_rawPhase_with_approximants
    (hU : (U : Filter ℕ) ≤ atTop)
    (hX : ∀ m r, UniformlyGraded (LocalComplementSpace N m) (X m r))
    (R : ℕ → ℕ → ℝ) (hR : ∀ m r i, ‖X m r i‖ ≤ R m r)
    (q : ℕ → GlobalJointTest) :
    ∃ (F : ∀ m, ℕ → PrimitiveFiniteForm U (LocalComplementSpace N m))
      (ν : ProbabilityMeasure (ℕ → ℝ))
      (Z : ℕ → ((ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ)),
      let b (m : ℕ) := fun a => physicalPadForm N U m (F m a)
      GlobalPhysicalMarginals N hN U (fun _ => ℕ) (fun m => catalogueDegrees U (FullRoleSpace N) (b m))
        (fun m => catalogueFamilies U (FullRoleSpace N) (b m)) ν ∧
      (∀ r, Z r ∈ Set.range (wickRestrictLp (globalJointCoords (q r))
        (ν : Measure (ℕ → ℝ)))) ∧
      (∀ r p, q r = .inr p → (Z r : (ℕ → ℝ) → ℝ) =ᵐ[(ν : Measure (ℕ → ℝ))]
        (fun x => x (globalPhysicalRawNum p))) ∧
      (∃ v : ℕ → ℕ → ((ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ),
        (∀ r p, q r = .inl p → ∀ a,
          (v r a : (ℕ → ℝ) → ℝ) =ᵐ[(ν : Measure (ℕ → ℝ))]
            (globalComplementExpression N U F p.1 (Nat.pair p.2.1 a) p.2.2).eval
              (FullAtomSpace N) U
              (ternaryMixedRoleDegree (globalPhysicalDegree (fun _ => ℕ)
                (fun m => catalogueDegrees U (FullRoleSpace N) (b m))))
              (ternaryMixedRoleCatalogue (fun i => Fin (N i))
                (globalPhysicalDegree (fun _ => ℕ) (fun m => catalogueDegrees U (FullRoleSpace N) (b m)))
                (globalPhysicalFamily N hN (fun _ => ℕ)
                  (fun m => catalogueDegrees U (FullRoleSpace N) (b m))
                  (fun m => catalogueFamilies U (FullRoleSpace N) (b m))))) ∧
        ∀ r, Tendsto (v r) atTop (𝓝 (Z r))) ∧
      ∀ (s : Finset ℕ) (c : ℕ → ℝ) (t : ℝ),
        Tendsto (fun i => ∫ x, smoothPhase t
          ((∑ r ∈ s, c r • globalJointPhysicalRole N hN X (q r) i) x)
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
  let M (r a : ℕ) := match q r with
    | .inl p => globalComplementExpression N U F p.1 (Nat.pair p.2.1 a) p.2.2
    | .inr p => ambientSingletonExpression (globalPhysicalRawNum p)
  let T (r i : ℕ) := globalJointPhysicalRole N hN X (q r) i
  have hM (r a : ℕ) (j : (M r a).J) : (M r a).idx j ∈ globalJointCoords (q r) := by
    revert j
    unfold M
    cases q r with
    | inl p => intro j; exact ⟨_,rfl⟩
    | inr p => intro j; exact Set.mem_singleton _
  have hC (r a : ℕ) : ∀ᶠ i in (U : Filter ℕ),
      dist ((M r a).physical (FullAtomSpace N) G W i) (T r i) ≤ ε a := by
    unfold M T
    generalize q r = p
    cases p with
    | inl p =>
      filter_upwards [hP p.1 p.2.1 a] with i hi
      change dist ((globalComplementExpression N U F p.1 (Nat.pair p.2.1 a) p.2.2).physical
        (FullAtomSpace N) G W i) (complementPhysicalRole N X p.1 p.2.1 p.2.2 i) ≤ _
      rw [globalComplementExpression_physical N hN U F]
      unfold complementPhysicalRole
      rw [(roleGaussianPullback _ (ternaryRoleSite_isometry p.2.2)).isometry.dist_eq,
        (roleGaussianPullback _ (physicalComplementMatrix_isometry N p.1 i)).isometry.dist_eq]
      simpa only [F,Nat.unpair_pair] using hi
    | inr p =>
      filter_upwards [] with i
      change dist ((ambientSingletonExpression (globalPhysicalRawNum p)).physical
        (FullAtomSpace N) G W i) (globalPhysicalRawRoleL2 N hN p i) ≤ _
      rw [globalPhysicalRawExpression_physical N hN U F]
      change dist (globalPhysicalRawRoleL2 N hN p i) (globalPhysicalRawRoleL2 N hN p i) ≤ _
      rw [dist_self]
      exact (hε a).le
  obtain ⟨Z,hZ,⟨v,hv,hvLim⟩,hZ'⟩ := prescribed_graded_joint_phase_model_with_realizations U
    (FullAtomSpace N) T G W hG hW ν hν M (fun r => globalJointCoords (q r)) hM ε hz hC
  refine ⟨F,ν,Z,hν,hZ,?_,⟨v,?_,hvLim⟩,hZ'⟩
  rotate_left
  · intro r p hp a
    have H := hv r a
    simpa only [M,hp] using H
  intro r p hp
  have hEq (a : ℕ) : v r a = v r 0 := by
    apply Lp.ext
    have h1 := hv r a
    have h0 := hv r 0
    simp only [M,hp] at h1 h0
    exact h1.trans h0.symm
  have hL : Z r = v r 0 := tendsto_nhds_unique (hvLim r) (by
    rw [funext hEq]
    exact tendsto_const_nhds)
  rw [hL]
  have H := hv r 0
  simp only [M,hp] at H
  refine H.trans (Eventually.of_forall ?_)
  intro x
  exact ambientSingletonExpression_eval (FullAtomSpace N) U G W (globalPhysicalRawNum p) x

#print axioms globalComplement_rawPhase_with_approximants
end Green17.PhaseHaar
