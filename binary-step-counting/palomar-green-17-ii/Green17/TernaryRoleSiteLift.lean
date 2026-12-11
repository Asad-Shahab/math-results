module
public import Green17.TernaryRoleRotation

public section
open Matrix
open scoped BigOperators
namespace Green17.PhaseHaar

variable {S A B C : Type*} [DecidableEq S]

@[expose] noncomputable def siteBlockLift (M : Matrix B A ℝ) : Matrix (S × B) (S × A) ℝ :=
  fun b a => if b.1 = a.1 then M b.2 a.2 else 0

theorem siteBlockLift_transpose (M : Matrix B A ℝ) :
    (siteBlockLift (S := S) M)ᵀ = siteBlockLift Mᵀ := by
  ext a b
  simp [siteBlockLift,eq_comm]

theorem siteBlockLift_one [DecidableEq A] : siteBlockLift (S := S) (1 : Matrix A A ℝ) = 1 := by
  ext b a
  rcases b with ⟨s,b⟩
  rcases a with ⟨t,a⟩
  by_cases h : s=t <;> simp [siteBlockLift,Matrix.one_apply,h]

theorem siteBlockLift_mul [Fintype S] [Fintype B] (M : Matrix C B ℝ) (N : Matrix B A ℝ) :
    siteBlockLift (S := S) (M*N) = siteBlockLift M * siteBlockLift N := by
  classical
  ext c a
  rcases c with ⟨s,c⟩
  rcases a with ⟨t,a⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  unfold siteBlockLift
  change (if s=t then (M*N) c a else 0) =
    ∑ r : S, ∑ b : B, (if s=r then M c b else 0) * (if r=t then N b a else 0)
  by_cases h : s=t
  · subst t
    rw [if_pos rfl,Matrix.mul_apply,Finset.sum_eq_single s]
    · simp
    · intro r _ hr
      simp [Ne.symm hr]
    · simp
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro r _
    by_cases hr : s=r
    · subst r
      simp [h]
    · simp [hr]

theorem siteBlockLift_smul (c : ℝ) (M : Matrix B A ℝ) :
    siteBlockLift (S := S) (c • M) = c • siteBlockLift M := by
  ext a b
  by_cases h : a.1=b.1 <;> simp [siteBlockLift,h]

theorem siteBlockLift_pow [Fintype S] [Fintype A] [DecidableEq A]
    (M : Matrix A A ℝ) (k : ℕ) :
    siteBlockLift (S := S) (M^k) = (siteBlockLift M)^k := by
  induction k with
  | zero => simpa only [pow_zero] using (siteBlockLift_one (S := S) (A := A))
  | succ k ih => rw [pow_succ,pow_succ,siteBlockLift_mul,ih]

@[expose] noncomputable def ternaryRoleSite (S : Type*) [DecidableEq S] (j : Fin 3) :
    Matrix (S × ternaryPhaseSupport) (S × Fin 2) ℝ :=
  siteBlockLift (ternaryRoleGaussianMatrix j)

theorem ternaryRoleSite_isometry [Fintype S] (j : Fin 3) :
    (ternaryRoleSite S j)ᵀ * ternaryRoleSite S j = 1 := by
  unfold ternaryRoleSite
  rw [siteBlockLift_transpose,← siteBlockLift_mul,ternaryRoleGaussian_isometry,siteBlockLift_one]

theorem ternaryRoleSite_gram [Fintype S] (j l : Fin 3) :
    (ternaryRoleSite S j)ᵀ * ternaryRoleSite S l =
      if j=l then 1 else (1/2 : ℝ) •
        (if l=j+1 then siteBlockLift ternaryRotation else (siteBlockLift ternaryRotation)ᵀ) := by
  unfold ternaryRoleSite
  rw [siteBlockLift_transpose,← siteBlockLift_mul,ternaryRoleGaussianGram_rotation]
  by_cases h : j=l
  · simp [h,siteBlockLift_one]
  by_cases g : l=j+1
  · simp [h,g,siteBlockLift_smul]
  · simp [h,g,siteBlockLift_smul,siteBlockLift_transpose]

#print axioms ternaryRoleSite_gram
end Green17.PhaseHaar
