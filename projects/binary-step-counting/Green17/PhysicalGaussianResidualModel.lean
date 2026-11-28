module
public import Green17.RawResidualCatalogue
public import Green17.TernaryMixedRoleModel

public section
open MeasureTheory ProbabilityTheory Filter Matrix
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable {J K : Type} [Encodable J] [Encodable K]
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
variable (s : J → ∀ i, S i) (D : K → ℕ)
variable (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))

abbrev PhysicalResidualLabel (J K : Type) := (J × Fin 2) ⊕ (K ⊕ K)

@[expose] def physicalResidualDegree : PhysicalResidualLabel J K → ℕ
  | .inl _ => 1
  | .inr (.inl k) => D k
  | .inr (.inr k) => D k

@[expose] noncomputable def physicalResidualCatalogue :
    ∀ k, GradeFamilies (fun i => S i × Fin 2) (physicalResidualDegree (J := J) D k)
  | .inl ⟨j,b⟩ => physicalRawPrimitive S (s j) b
  | .inr (.inl k) => A k
  | .inr (.inr k) => physicalResidualFamily S U hU s (A k)

@[expose] def physicalResidualRawRead (x : ℕ → ℝ) (j : (J × Fin 2) × Fin 3) : ℝ :=
  x (ternaryMixedRoleLabel (Sum.inl j.1 : PhysicalResidualLabel J K) j.2)

@[expose] def physicalResidualTailRead (x : ℕ → ℝ) (k : K × Fin 3) : ℝ :=
  x (ternaryMixedRoleLabel (Sum.inr (Sum.inr k.1) : PhysicalResidualLabel J K) k.2)

set_option maxHeartbeats 250000 in
/-- The original, raw and projected residual primitives are on one actual
Gaussian probability space. The whole raw three-role process is independent
of the whole residual three-role process. -/
theorem exists_physicalGaussianResidual_model
    (hD : ∀ k, 0 < D k)
    (hA : ∀ k, gradeClass _ U _ (A k) ∈ rolePrimitiveSpace S U (D k)) :
    ∃ ν : ProbabilityMeasure (ℕ → ℝ),
      TernaryMixedRoleMarginals S U (physicalResidualDegree (J := J) D)
        (physicalResidualCatalogue S U hU s D A) ν ∧
      IndepFun (physicalResidualRawRead (J := J) (K := K))
        (physicalResidualTailRead (J := J) (K := K)) (ν : Measure (ℕ → ℝ)) := by
  let D' := physicalResidualDegree (J := J) D
  let A' := physicalResidualCatalogue S U hU s D A
  have hD' (k : PhysicalResidualLabel J K) : 0 < D' k := by
    rcases k with ⟨_,_⟩ | (k | k)
    · exact Nat.one_pos
    · exact hD k
    · exact hD k
  have hA' (k : PhysicalResidualLabel J K) : gradeClass _ U _ (A' k) ∈ rolePrimitiveSpace S U (D' k) := by
    rcases k with ⟨j,b⟩ | (k | k)
    · exact physicalRawPrimitive_primitive _ U (s j) b
    · exact hA k
    · exact physicalResidualFamily_primitive S U hU s _ (hA k)
  obtain ⟨ν,_,hν⟩ := exists_ternaryMixedRole_model S U D' A' hD' hA'
  change ∃ ν : ProbabilityMeasure (ℕ → ℝ), TernaryMixedRoleMarginals S U D' A' ν ∧ _
  refine ⟨ν,hν,?_⟩
  let β (i : ℕ) := S i × ternaryPhaseSupport
  let E : ℕ → ℕ := ternaryMixedRoleDegree D'
  let B : ∀ k, GradeFamilies β (E k) := ternaryMixedRoleCatalogue S D' A'
  let C : ℕ → ℕ → ℝ := primitiveListCovariance β U E B
  have hps (g : Bool → ℕ) : (Matrix.of (fun a b => C (g a) (g b))).PosSemidef :=
    primitive_covariance_posSemidef β U (E ∘ g) (fun k => B (g k))
  let pf (j : (J × Fin 2) × Fin 3) :=
    ternaryMixedRoleLabel (Sum.inl j.1 : PhysicalResidualLabel J K) j.2
  let tf (k : K × Fin 3) :=
    ternaryMixedRoleLabel (Sum.inr (Sum.inr k.1) : PhysicalResidualLabel J K) k.2
  refine gaussianCoordinateLaws_indep_prefix_tail ν C
    (primitiveCoordinateLaws β U E B ν hν) hps pf tf ?_
  rintro ⟨⟨p,b⟩,j⟩ ⟨k,l⟩
  change C (ternaryMixedRoleLabel (Sum.inl (p,b) : PhysicalResidualLabel J K) j)
    (ternaryMixedRoleLabel (Sum.inr (Sum.inr k) : PhysicalResidualLabel J K) l) = 0
  exact (ternaryMixedRole_covariance_label S U D' A'
    (Sum.inl (p,b)) (Sum.inr (Sum.inr k)) j l).trans
    (physicalResidualFamily_cross_raw S U hU s (A k) p b j l)

#print axioms exists_physicalGaussianResidual_model
end Green17.PhaseHaar
