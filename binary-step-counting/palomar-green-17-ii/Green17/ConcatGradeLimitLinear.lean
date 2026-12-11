module
public import Green17.ConcatGradeLimit

public section
open Filter
namespace Green17.SymmetricChaos

variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
variable (ιn : ℕ → Type*) [∀ i, Fintype (ιn i)] [∀ i, DecidableEq (ιn i)] {p q : ℕ}

local notation "G[" d "]" => GradeLimit ιn U d
local notation "cl[" d "]" => HilbertUltra.familyClassLinear (fun i => symmetricGrade (ι := ιn i) d) U

theorem concatLimit_add_left (a a' : G[p]) (b : G[q]) :
    concatLimit U hU ιn (a+a') b = concatLimit U hU ιn a b + concatLimit U hU ιn a' b := by
  obtain ⟨A,rfl⟩ := HilbertUltra.familyClass_surjective _ U hU a
  obtain ⟨A',rfl⟩ := HilbertUltra.familyClass_surjective _ U hU a'
  obtain ⟨B,rfl⟩ := HilbertUltra.familyClass_surjective _ U hU b
  change concatLimit U hU ιn (cl[p] A + cl[p] A') (cl[q] B) =
    concatLimit U hU ιn (cl[p] A) (cl[q] B) + concatLimit U hU ιn (cl[p] A') (cl[q] B)
  rw [← map_add, show concatLimit U hU ιn (cl[p] A) (cl[q] B) =
    cl[p+q] (concatFamilies ιn A B) from concatLimit_class U hU ιn A B,
    show concatLimit U hU ιn (cl[p] A') (cl[q] B) = cl[p+q] (concatFamilies ιn A' B) from
      concatLimit_class U hU ιn A' B, ← map_add]
  simp only [HilbertUltra.familyClassLinear_apply,concatLimit_class]
  congr 1
  apply Subtype.ext
  exact funext fun i => concatGrade_add_left (A.val i) (A'.val i) (B.val i)

theorem concatLimit_add_right (a : G[p]) (b b' : G[q]) :
    concatLimit U hU ιn a (b+b') = concatLimit U hU ιn a b + concatLimit U hU ιn a b' := by
  obtain ⟨A,rfl⟩ := HilbertUltra.familyClass_surjective _ U hU a
  obtain ⟨B,rfl⟩ := HilbertUltra.familyClass_surjective _ U hU b
  obtain ⟨B',rfl⟩ := HilbertUltra.familyClass_surjective _ U hU b'
  change concatLimit U hU ιn (cl[p] A) (cl[q] B + cl[q] B') =
    concatLimit U hU ιn (cl[p] A) (cl[q] B) + concatLimit U hU ιn (cl[p] A) (cl[q] B')
  rw [← map_add, show concatLimit U hU ιn (cl[p] A) (cl[q] B) =
    cl[p+q] (concatFamilies ιn A B) from concatLimit_class U hU ιn A B,
    show concatLimit U hU ιn (cl[p] A) (cl[q] B') = cl[p+q] (concatFamilies ιn A B') from
      concatLimit_class U hU ιn A B', ← map_add]
  simp only [HilbertUltra.familyClassLinear_apply,concatLimit_class]
  congr 1
  apply Subtype.ext
  exact funext fun i => concatGrade_add_right (A.val i) (B.val i) (B'.val i)

theorem concatLimit_smul_left (c : ℝ) (a : G[p]) (b : G[q]) :
    concatLimit U hU ιn (c • a) b = c • concatLimit U hU ιn a b := by
  obtain ⟨A,rfl⟩ := HilbertUltra.familyClass_surjective _ U hU a
  obtain ⟨B,rfl⟩ := HilbertUltra.familyClass_surjective _ U hU b
  change concatLimit U hU ιn (c • cl[p] A) (cl[q] B) = c • concatLimit U hU ιn (cl[p] A) (cl[q] B)
  rw [← map_smul, show concatLimit U hU ιn (cl[p] A) (cl[q] B) =
    cl[p+q] (concatFamilies ιn A B) from concatLimit_class U hU ιn A B, ← map_smul]
  simp only [HilbertUltra.familyClassLinear_apply,concatLimit_class]
  congr 1
  apply Subtype.ext
  exact funext fun i => concatGrade_smul_left c (A.val i) (B.val i)

theorem concatLimit_smul_right (c : ℝ) (a : G[p]) (b : G[q]) :
    concatLimit U hU ιn a (c • b) = c • concatLimit U hU ιn a b := by
  obtain ⟨A,rfl⟩ := HilbertUltra.familyClass_surjective _ U hU a
  obtain ⟨B,rfl⟩ := HilbertUltra.familyClass_surjective _ U hU b
  change concatLimit U hU ιn (cl[p] A) (c • cl[q] B) = c • concatLimit U hU ιn (cl[p] A) (cl[q] B)
  rw [← map_smul, show concatLimit U hU ιn (cl[p] A) (cl[q] B) =
    cl[p+q] (concatFamilies ιn A B) from concatLimit_class U hU ιn A B, ← map_smul]
  simp only [HilbertUltra.familyClassLinear_apply,concatLimit_class]
  congr 1
  apply Subtype.ext
  exact funext fun i => concatGrade_smul_right c (A.val i) (B.val i)

@[expose] noncomputable def concatLimitLinear : G[p] →ₗ[ℝ] G[q] →ₗ[ℝ] G[p+q] where
  toFun a := {
    toFun := concatLimit U hU ιn a
    map_add' := concatLimit_add_right U hU ιn a
    map_smul' := fun c b => concatLimit_smul_right U hU ιn c a b }
  map_add' a b := LinearMap.ext fun d => concatLimit_add_left U hU ιn a b d
  map_smul' c a := LinearMap.ext fun b => concatLimit_smul_left U hU ιn c a b

#print axioms concatLimitLinear
end Green17.SymmetricChaos
