module
public import Green17.PhysicalRawPrimitives
public import Green17.TernaryLimitRotation
public import Green17.HilbertUltraMetric

public section
open Matrix WithLp
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem roleTensorGrade_gradeOneCoordinate_apply (M : Matrix B A ℝ) (a : A) (u : Fin 1 → B) :
    (roleTensorGrade M (gradeOneCoordinate a)).val.ofLp u = M (u 0) a := by
  change (wordTensor M 1 *ᵥ (Pi.single (fun _ : Fin 1 => a) (1:ℝ))) u = _
  simp [Matrix.mulVec,dotProduct_single,wordTensor]

/-- The finite role rotation acts only on the two scores at a selected site.
In the infinite limit, this is what makes the raw span a reducing subspace. -/
theorem roleTensorGrade_gradeOneCoordinate_siteBlock
    {S : Type*} [Fintype S] [DecidableEq S] (M : Matrix B A ℝ) (s : S) (k : A) :
    roleTensorGrade (siteBlockLift (S := S) M) (gradeOneCoordinate (s,k)) =
      ∑ b : B, M b k • gradeOneCoordinate (s,b) := by
  classical
  apply Subtype.ext
  ext u
  simp only [Submodule.coe_sum,Submodule.coe_smul]
  change (roleTensorGrade (siteBlockLift (S := S) M) (gradeOneCoordinate (s,k))).val.ofLp u =
    EuclideanSpace.proj u (∑ b : B, M b k • (gradeOneCoordinate (s,b)).val)
  rw [roleTensorGrade_gradeOneCoordinate_apply,siteBlockLift]
  simp only [map_sum,map_smul,smul_eq_mul,EuclideanSpace.coe_proj,gradeOneCoordinate,PiLp.single_apply]
  have hh (b : B) : u = (fun _ => (s,b)) ↔ u 0 = (s,b) := by
    refine ⟨fun h => congrFun h 0,fun h => ?_⟩
    funext i
    rwa [show i = 0 from Subsingleton.elim _ _]
  simp_rw [hh]
  by_cases h : (u 0).1 = s
  · rw [ite_eq_left h,Finset.sum_eq_single (u 0).2]
    · have he : u 0 = (s, (u 0).2) := Prod.ext h rfl
      rw [ite_eq_left he, mul_one]
    · intro b _ hb
      have hn : u 0 ≠ (s,b) := fun he => hb (congrArg Prod.snd he).symm
      simp [hn]
    · simp
  · rw [ite_eq_right h]
    symm
    apply Finset.sum_eq_zero
    intro b _
    have hn : u 0 ≠ (s,b) := fun he => h (congrArg Prod.fst he)
    simp [hn]

open Green17.HilbertUltra

theorem ternaryLimitRotation_physicalRawPrimitive
    (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (U : Ultrafilter ℕ) (s : ∀ i, S i) (k : Fin 2) :
    ternaryLimitRotation S U 1 (gradeClass _ U 1 (physicalRawPrimitive S s k)) =
      ∑ b : Fin 2, ternaryRotation b k • gradeClass _ U 1 (physicalRawPrimitive S s b) := by
  unfold ternaryLimitRotation
  rw [limitOperator_familyClass]
  change familyClassLinear (ternaryRoleGrade S 1) U _ =
    ∑ b : Fin 2, ternaryRotation b k •
      familyClassLinear (ternaryRoleGrade S 1) U (physicalRawPrimitive S s b)
  simp_rw [← map_smul]
  rw [← map_sum]
  congr 1
  apply Subtype.ext
  funext i
  change roleTensorGrade (ternarySiteRotation (S i)) (gradeOneCoordinate (s i,k)) = _
  rw [ternarySiteRotation,roleTensorGrade_gradeOneCoordinate_siteBlock]
  simp only [Fin.sum_univ_two]
  rfl

#print axioms roleTensorGrade_gradeOneCoordinate_siteBlock
#print axioms ternaryLimitRotation_physicalRawPrimitive
end Green17.PhaseHaar
