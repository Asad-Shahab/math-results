module
public import Green17.PhysicalRoleSupport
public import Green17.LinearReferenceMoments
public import Green17.GaussianRoleMoments

public section
open Filter Matrix WithLp
open scoped BigOperators Topology InnerProductSpace
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable {A : Type*} [Fintype A] [DecidableEq A]

@[expose] noncomputable def gradeOneCoordinate (a : A) : symmetricGrade (ι := A) 1 :=
  ⟨EuclideanSpace.single (fun _ => a) 1, symmetric_degree_one _⟩

theorem gradeOneCoordinate_norm (a : A) : ‖gradeOneCoordinate a‖ = 1 := by
  change ‖EuclideanSpace.single (fun _ : Fin 1 => a) (1 : ℝ)‖ = 1
  rw [PiLp.norm_single, norm_one]

theorem gradeOneCoordinate_siteSupported {S B : Type*} [Fintype S] [DecidableEq S]
    [Fintype B] [DecidableEq B] (s : S) (k : B) :
    gradeSiteSupported {s} (gradeOneCoordinate (s,k)) := by
  rintro u ⟨i,hi⟩
  have hn : (fun _ : Fin 1 => (s,k)) ≠ u := by
    intro he
    apply hi
    change (u i).1 = s
    rw [← he]
  change ((EuclideanSpace.single (fun _ : Fin 1 => (s,k)) (1 : ℝ))) u = 0
  simp only [PiLp.single_apply, if_neg (Ne.symm hn)]

theorem roleTensorGrade_gradeOneCoordinate_cross {B C : Type*} [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] (M : Matrix C A ℝ) (N : Matrix C B ℝ) (a : A) (b : B) :
    ⟪roleTensorGrade M (gradeOneCoordinate a),roleTensorGrade N (gradeOneCoordinate b)⟫_ℝ =
      (Mᵀ * N) a b := by
  rw [roleTensorGrade_crossInner]
  change (Pi.single (fun _ : Fin 1 => a) (1 : ℝ)) ⬝ᵥ
    (wordTensor (Mᵀ*N) 1 *ᵥ Pi.single (fun _ : Fin 1 => b) (1 : ℝ)) = _
  rw [single_dotProduct,one_mul]
  simp [Matrix.mulVec, dotProduct_single,wordTensor,Fin.prod_univ_one]

variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]

@[expose] noncomputable def physicalRawPrimitive (s : ∀ i, S i) (k : Fin 2) :
    GradeFamilies (fun i => S i × Fin 2) 1 :=
  ⟨fun i => gradeOneCoordinate (s i,k),1,fun i => (gradeOneCoordinate_norm (s i,k)).le⟩

theorem physicalRawPrimitive_primitive (U : Ultrafilter ℕ) (s : ∀ i, S i) (k : Fin 2) :
    gradeClass _ U 1 (physicalRawPrimitive S s k) ∈ rolePrimitiveSpace S U 1 :=
  degree_one_is_primitive _ U _

/-- The actual selected raw coordinate pair has exactly the same Gram as the
one-site Gaussian replacement block; different sites have zero covariance. -/
theorem physicalRawPrimitive_covariance (U : Ultrafilter ℕ)
    (s t : ∀ i, S i) (j l : Fin 3) (k b : Fin 2) (a : Bool)
    (ha : ∀ᶠ i in (U : Filter ℕ), (s i = t i) ↔ a = true) :
    primitivePairCovariance _ U
      (ternaryRoleImage S j (physicalRawPrimitive S s k))
      (ternaryRoleImage S l (physicalRawPrimitive S t b)) =
      if a then ((ternaryRoleGaussianMatrix j)ᵀ * ternaryRoleGaussianMatrix l) k b else 0 := by
  rw [primitivePairCovariance_same_grade _ U 1]
  let R := ((ternaryRoleGaussianMatrix j)ᵀ * ternaryRoleGaussianMatrix l) k b
  have H := HilbertUltra.tendsto_inner_familyClass _ U
    (ternaryRoleImage S j (physicalRawPrimitive S s k))
    (ternaryRoleImage S l (physicalRawPrimitive S t b))
  have hh : (fun i => inner ℝ ((ternaryRoleImage S j (physicalRawPrimitive S s k)).val i)
      ((ternaryRoleImage S l (physicalRawPrimitive S t b)).val i)) =ᶠ[(U : Filter ℕ)]
        (fun _ => if a then R else 0) := by
    filter_upwards [ha] with i hi
    change ⟪roleTensorGrade (ternaryRoleSite (S i) j) (gradeOneCoordinate (s i,k)),
      roleTensorGrade (ternaryRoleSite (S i) l) (gradeOneCoordinate (t i,b))⟫_ℝ = _
    rw [roleTensorGrade_gradeOneCoordinate_cross]
    unfold ternaryRoleSite
    rw [siteBlockLift_transpose,← siteBlockLift_mul]
    simp only [siteBlockLift,hi]
    rfl
  rw [tendsto_nhds_unique (H.congr' hh) tendsto_const_nhds]
  simp [R]

/-- A degree-one selected raw coordinate is orthogonal to every genuinely
complement-supported primitive label, in every pair of roles. -/
theorem physicalRawPrimitive_complement_covariance (U : Ultrafilter ℕ)
    (s : ∀ i, S i) (Q : ∀ i, Set (S i)) (k : Fin 2) {d : ℕ}
    (b : GradeFamilies (fun i => S i × Fin 2) d) (j l : Fin 3)
    (h : ∀ᶠ i in (U : Filter ℕ), s i ∉ Q i ∧ gradeSiteSupported (Q i) (b.val i)) :
    primitivePairCovariance _ U (ternaryRoleImage S j (physicalRawPrimitive S s k))
      (ternaryRoleImage S l b) = 0 := by
  apply ternaryRoleImage_disjoint_covariance S U Nat.one_pos (fun i => {s i}) Q
  filter_upwards [h] with i hi
  exact ⟨Set.disjoint_singleton_left.mpr hi.1, gradeOneCoordinate_siteSupported (s i) k,hi.2⟩

#print axioms physicalRawPrimitive_covariance
#print axioms physicalRawPrimitive_complement_covariance
end Green17.PhaseHaar
