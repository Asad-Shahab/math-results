module
public import Green17.NormalizedRolePrefixBasis
public import Green17.TernaryRoleLinearIdentity

public section
open Filter
open scoped BigOperators InnerProductSpace
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable {K : Type}
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
variable (D : K → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
variable (v : ∀ d, ℕ → GradeLimit (fun i => S i × Fin 2) U d) (m : ℕ → ℕ → ℕ)

/-- Data of every selected finite projection, before its role copies are
enrolled into one Gaussian catalogue. -/
structure RoleProjectionData where
  size : ℕ → ℕ → ℕ
  head : ∀ n d, Fin (size n d) → GradeFamilies (fun i => S i × Fin 2) d
  pend : ∀ n k, GradeFamilies (fun i => S i × Fin 2) (D k)
  coeff : ∀ n k, Fin (size n (D k)) → ℝ
  head_mem : ∀ n d j, gradeClass _ U d (head n d j) ∈ ternaryRolePrefix S U d (v d) (m n d)
  head_primitive : ∀ n d j, gradeClass _ U d (head n d j) ∈ rolePrimitiveSpace S U d
  head_normal : ∀ n d j k, primitivePairCovariance _ U (head n d j) (head n d k) = if j=k then 1 else 0
  head_span : ∀ n d z, z ∈ ternaryRolePrefix S U d (v d) (m n d) →
    ∃ c : Fin (size n d) → ℝ, z = ∑ j, c j • gradeClass _ U d (head n d j)
  pend_mem : ∀ n k, gradeClass _ U (D k) (pend n k) ∈ (ternaryRolePrefix S U (D k) (v (D k)) (m n (D k)))ᗮ
  pend_primitive : ∀ n k, gradeClass _ U (D k) (pend n k) ∈ rolePrimitiveSpace S U (D k)
  split : ∀ n k, gradeClass _ U (D k) (A k) =
    (∑ j, coeff n k j • gradeClass _ U (D k) (head n (D k) j)) + gradeClass _ U (D k) (pend n k)

include hU in
theorem exists_roleProjectionData
    (hv : ∀ d i, v d i ∈ rolePrimitiveSpace S U d)
    (hA : ∀ k, gradeClass _ U (D k) (A k) ∈ rolePrimitiveSpace S U (D k)) :
    Nonempty (RoleProjectionData S U D A v m) := by
  classical
  have H (n d : ℕ) := exists_normalizedRolePrefix_basis S U hU d (v d) (hv d) (m n d)
  choose size H hH hpH hnH spanH using H
  have Hp (n : ℕ) (k : K) :
      ∃ (t : GradeFamilies (fun i => S i × Fin 2) (D k)) (c : Fin (size n (D k)) → ℝ),
        gradeClass _ U (D k) t ∈ (ternaryRolePrefix S U (D k) (v (D k)) (m n (D k)))ᗮ ∧
        gradeClass _ U (D k) t ∈ rolePrimitiveSpace S U (D k) ∧
        gradeClass _ U (D k) (A k) =
          (∑ j, c j • gradeClass _ U (D k) (H n (D k) j)) + gradeClass _ U (D k) t := by
    obtain ⟨p,hp,t,ht,_,htp,he⟩ := exists_ternaryPrimitivePrefix_split S U hU (D k)
      (v (D k)) (hv (D k)) (m n (D k)) (gradeClass _ U (D k) (A k)) (hA k)
    obtain ⟨a,ha⟩ := HilbertUltra.familyClass_surjective (ternaryRoleGrade S (D k)) U hU t
    change gradeClass _ U (D k) a = t at ha
    obtain ⟨c,hc⟩ := spanH n (D k) p hp
    refine ⟨a,c,?_,?_,?_⟩
    · rwa [ha]
    · rwa [ha]
    · rwa [ha,← hc]
  choose tails coeff htm htp hEq using Hp
  exact ⟨⟨size,H,tails,coeff,hH,hpH,hnH,spanH,htm,htp,hEq⟩⟩

#print axioms exists_roleProjectionData
end Green17.PhaseHaar
