module
public import Green17.PhysicalRoleSupport
public import Green17.RolePrimitiveTransport

public section
open Matrix Filter WithLp
open scoped BigOperators Matrix.Norms.L2Operator
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable {A B : Type*} [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B]

@[expose] def physicalEmbeddingMatrix (e : A ↪ B) : Matrix B A ℝ :=
  fun b a => if b = e a then 1 else 0

theorem physicalEmbeddingMatrix_isometry (e : A ↪ B) :
    (physicalEmbeddingMatrix e)ᵀ * physicalEmbeddingMatrix e = 1 := by
  ext i j
  rw [Matrix.mul_apply,Finset.sum_eq_single (e i)]
  · simp [physicalEmbeddingMatrix,Matrix.one_apply,e.injective.eq_iff]
  · intro b _ h
    simp [physicalEmbeddingMatrix,h]
  · simp

variable {S C : Type*} [Fintype S] [DecidableEq S] [Fintype C] [DecidableEq C]

@[expose] def physicalSiteEmbedding (P : Set S) : (P × C) ↪ (S × C) :=
  ⟨fun q => (q.1.val,q.2),fun x y h => Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun z : S × C => z.2) h)⟩

theorem padding_siteSupported (P : Set S) [Fintype P] [DecidablePred (· ∈ P)] {d : ℕ}
    (a : symmetricGrade (ι := P × C) d) :
    gradeSiteSupported P (roleTensorGrade (physicalEmbeddingMatrix (physicalSiteEmbedding P)) a) := by
  classical
  rintro w ⟨j,hj⟩
  change (wordTensor (physicalEmbeddingMatrix (physicalSiteEmbedding P)) d *ᵥ a.val.ofLp) w = 0
  rw [Matrix.mulVec,dotProduct]
  apply Finset.sum_eq_zero
  intro b _
  have hb : wordTensor (physicalEmbeddingMatrix (physicalSiteEmbedding P)) d w b = 0 := by
    unfold wordTensor
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    unfold physicalEmbeddingMatrix
    have hn : w j ≠ physicalSiteEmbedding P (b j) := by
      intro he
      apply hj
      rw [he]
      exact (b j).1.property
    exact if_neg hn
  rw [hb,zero_mul]

variable (S' : ℕ → Type*) [∀ i, Fintype (S' i)] [∀ i, DecidableEq (S' i)]
  (P : ∀ i, Set (S' i)) [∀ i, Fintype (P i)] [∀ i, DecidablePred (· ∈ P i)]
local notation "M" => (fun i => physicalEmbeddingMatrix (physicalSiteEmbedding (C := Fin 2) (P i)))

@[expose] noncomputable def padPhysicalFamilies {d : ℕ}
    (a : GradeFamilies (fun i => P i × Fin 2) d) : GradeFamilies (fun i => S' i × Fin 2) d :=
  roleTensorFamilies _ _ M zero_le_one
    (fun i => roleMatrix_opNorm_le_one _ (physicalEmbeddingMatrix_isometry _)) a

theorem padPhysicalFamilies_supported {d : ℕ} (a : GradeFamilies (fun i => P i × Fin 2) d) (i : ℕ) :
    gradeSiteSupported (P i) ((padPhysicalFamilies S' P a).val i) :=
  padding_siteSupported (P i) (a.val i)

theorem padPhysicalFamilies_primitive (U : Ultrafilter ℕ) {d : ℕ}
    (a : GradeFamilies (fun i => P i × Fin 2) d)
    (ha : gradeClass _ U d a ∈ rolePrimitiveSpace (fun i => P i) U d) :
    gradeClass _ U d (padPhysicalFamilies S' P a) ∈ rolePrimitiveSpace S' U d :=
  roleTensorFamilies_primitive _ _ U M zero_le_one
    (fun i => roleMatrix_opNorm_le_one _ (physicalEmbeddingMatrix_isometry _))
    zero_le_one (fun i => roleMatrix_transpose_opNorm_le_one _ (physicalEmbeddingMatrix_isometry _)) a ha

#print axioms padPhysicalFamilies_primitive
#print axioms padPhysicalFamilies_supported
end Green17.PhaseHaar
