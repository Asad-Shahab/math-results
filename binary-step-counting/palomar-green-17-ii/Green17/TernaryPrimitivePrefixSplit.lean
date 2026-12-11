module
public import Green17.TernaryRolePrefixCovariance

public section
open Filter
open scoped InnerProductSpace
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.ReducingPrefix

variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) (d : ℕ)

noncomputable abbrev rolePrimitiveSpace :=
  (HilbertUltra.decomposables (lowerGradeGenerators (fun i => S i × Fin 2) U d))ᗮ

include hU
theorem rolePrimitiveSpace_rotation (x : GradeLimit (fun i => S i × Fin 2) U d)
    (hx : x ∈ rolePrimitiveSpace S U d) :
    ternaryLimitRotation S U d x ∈ rolePrimitiveSpace S U d := by
  obtain ⟨a,rfl⟩ := HilbertUltra.familyClass_surjective (ternaryRoleGrade S d) U hU x
  exact ternaryLimitRotation_primitive S U d a hx

include hU
theorem rolePrimitiveSpace_rotation_pow (k : ℕ) (x : GradeLimit (fun i => S i × Fin 2) U d)
    (hx : x ∈ rolePrimitiveSpace S U d) :
    ((ternaryLimitRotation S U d)^k) x ∈ rolePrimitiveSpace S U d := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ']
    exact rolePrimitiveSpace_rotation S U hU d _ ih

theorem ternaryRolePrefix_le_primitive (v : ℕ → GradeLimit (fun i => S i × Fin 2) U d)
    (hv : ∀ n, v n ∈ rolePrimitiveSpace S U d) (m : ℕ) :
    ternaryRolePrefix S U d v m ≤ rolePrimitiveSpace S U d := by
  unfold ternaryRolePrefix sixOrbitPrefix
  apply Submodule.span_le.2
  rintro _ ⟨⟨i,k⟩,rfl⟩
  exact rolePrimitiveSpace_rotation_pow S U hU d k.val _ (hv i.val)

/-- The prefix and projected tail are both primitive, not merely orthogonal. -/
theorem exists_ternaryPrimitivePrefix_split (v : ℕ → GradeLimit (fun i => S i × Fin 2) U d)
    (hv : ∀ n, v n ∈ rolePrimitiveSpace S U d) (m : ℕ) (x : GradeLimit (fun i => S i × Fin 2) U d)
    (hx : x ∈ rolePrimitiveSpace S U d) :
    ∃ p ∈ ternaryRolePrefix S U d v m,
      ∃ t ∈ (ternaryRolePrefix S U d v m)ᗮ,
        p ∈ rolePrimitiveSpace S U d ∧ t ∈ rolePrimitiveSpace S U d ∧ x = p+t := by
  let P := ternaryRolePrefix S U d v m
  letI : FiniteDimensional ℝ P := sixOrbitPrefix_finite (ternaryLimitRotation S U d) v m
  obtain ⟨p,hp,t,ht,h⟩ := P.exists_add_mem_mem_orthogonal x
  have hp' := ternaryRolePrefix_le_primitive S U hU d v hv m hp
  refine ⟨p,hp,t,ht,hp',?_,h⟩
  have he : x-p=t := by rw [h]; abel
  rw [← he]
  exact Submodule.sub_mem _ hx hp'

#print axioms exists_ternaryPrimitivePrefix_split
end Green17.PhaseHaar
