module
public import Green17.PrescribedJointPrimitiveModel
public import Green17.PrimitiveCatalogueLabels
public import Green17.RoleApproximationBounds

public section
open Filter MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Topology Matrix.Norms.L2Operator InnerProductSpace
namespace Green17.SymmetricChaos
open HermiteProduct

variable (U : Ultrafilter ℕ) (β : ℕ → Type*)
  [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
variable (α : ℕ → ℕ → Type*)
  [∀ r i, Fintype (α r i)] [∀ r i, DecidableEq (α r i)]

@[expose] noncomputable def roleCatalogueForms
    (M : ∀ r i, Matrix (β i) (α r i) ℝ) (hiso : ∀ r i, (M r i)ᵀ*M r i = 1)
    (F : ∀ r, ℕ → PrimitiveFiniteForm U (α r)) (k : ℕ) :
    PrimitiveFiniteForm U β :=
  let r := (Nat.unpair k).1
  (F r (Nat.unpair k).2).roleMap U (α r) β (M r) zero_le_one
    (fun i => roleMatrix_opNorm_le_one (M r i) (hiso r i))
    zero_le_one (fun i => roleMatrix_transpose_opNorm_le_one (M r i) (hiso r i))

def roleCatalogueSupport (C : ℕ → PrimitiveFiniteForm U β) (r : ℕ) : Set ℕ :=
  {j | ∃ (n : ℕ) (a : (C (Nat.pair r n)).J),
    j = primitiveCatalogueIndex U β C ⟨Nat.pair r n,a⟩}

/-- Realize a countable system of Gaussian role pullbacks in one law, retaining
the exact local provenance of every primitive coordinate and role-locality
of each completed feature. The choice of local approximants precedes transport. -/
theorem countable_role_local_joint_model (hU : (U : Filter ℕ) ≤ atTop)
    (M : ∀ r i, Matrix (β i) (α r i) ℝ) (hiso : ∀ r i, (M r i)ᵀ*M r i = 1)
    (X : ∀ r i, (α r i → ℝ) →₂[std (α r i)] ℝ)
    (hX : ∀ r, UniformlyGraded (α r) (X r)) (R : ℕ → ℝ) (hR : ∀ r i, ‖X r i‖ ≤ R r) :
    ∃ (F : ∀ r, ℕ → PrimitiveFiniteForm U (α r))
      (ν : ProbabilityMeasure (ℕ → ℝ)) (V : ℕ → ((ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ)),
      let C := roleCatalogueForms U β α M hiso F
      AmbientMarginals β U (catalogueDegrees U β C) (catalogueFamilies U β C) ν ∧
      (∀ r, V r ∈ Set.range (wickRestrictLp (roleCatalogueSupport U β C r) (ν : Measure (ℕ → ℝ)))) ∧
      ∀ (s : Finset ℕ) (c : ℕ → ℝ) (t : ℝ),
        Tendsto (fun i => ∫ x, smoothPhase t
          ((∑ r ∈ s, c r • roleGaussianPullback (M r i) (hiso r i) (X r i)) x) ∂std (β i))
          (U : Filter ℕ) (𝓝 (∫ x, smoothPhase t ((∑ r ∈ s, c r • V r) x) ∂(ν : Measure (ℕ → ℝ)))) := by
  let ε (n : ℕ) := (1:ℝ) / (n+1)
  have hpos (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hz : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose F hF using fun r n => exists_role_local_primitive_approximation U (α r) β hU (M r)
    (hiso r) (X r) (hX r) (R r) (hR r) (ε n) (hpos n)
  let C := roleCatalogueForms U β α M hiso F
  let D := catalogueDegrees U β C
  let B := catalogueFamilies U β C
  let E (r n : ℕ) := catalogueExpression U β C (Nat.pair r n)
  let Y (r i : ℕ) := roleGaussianPullback (M r i) (hiso r i) (X r i)
  have hD := catalogueDegrees_pos U β C
  have hB := catalogueFamilies_primitive U β C
  obtain ⟨ν,_,hν⟩ := exists_countable_primitive_model β U D hD B hB
  have hE (r n : ℕ) (j : (E r n).J) : (E r n).idx j ∈ roleCatalogueSupport U β C r :=
    ⟨n,j,rfl⟩
  have hc (r n : ℕ) : ∀ᶠ i in (U : Filter ℕ), dist ((E r n).physical β D B i) (Y r i) ≤ ε n := by
    let L (k : ℕ × ℕ) : PrimitiveFiniteForm U β :=
      (F k.1 k.2).roleMap U (α k.1) β (M k.1) zero_le_one
        (fun i => roleMatrix_opNorm_le_one (M k.1 i) (hiso k.1 i)) zero_le_one
        (fun i => roleMatrix_transpose_opNorm_le_one (M k.1 i) (hiso k.1 i))
    have he : C (Nat.pair r n) = L (r,n) := congrArg L (Nat.unpair_pair r n)
    simpa only [E,D,B,catalogueExpression_physical,he,L,Y] using hF r n
  obtain ⟨V,hS,hV⟩ := prescribed_graded_joint_phase_model U β Y D B hD hB ν hν
    E (roleCatalogueSupport U β C) hE ε hz hc
  exact ⟨F,ν,V,hν,hS,hV⟩

#print axioms countable_role_local_joint_model
end Green17.SymmetricChaos
