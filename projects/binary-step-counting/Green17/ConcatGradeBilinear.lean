module
public import Green17.SymmetricGradeUltra
public import Mathlib.Analysis.Normed.Operator.Bilinear

public section
set_option maxHeartbeats 800000
open WithLp
open scoped BigOperators
namespace Green17.SymmetricChaos

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p q : ℕ}

theorem concatGrade_add_left (a a' : symmetricGrade (ι := ι) p) (b : symmetricGrade (ι := ι) q) :
    concatGrade (a+a') b = concatGrade a b + concatGrade a' b := by
  apply Subtype.ext
  apply (WithLp.ofLp_injective 2)
  funext u
  change symmetrize (appendTensor (fun v => a.val.ofLp v+a'.val.ofLp v) b.val.ofLp) u =
    symmetrize (appendTensor a.val.ofLp b.val.ofLp) u +
    symmetrize (appendTensor a'.val.ofLp b.val.ofLp) u
  simp only [symmetrize,appendTensor,add_mul,Finset.sum_add_distrib,mul_add]

theorem concatGrade_add_right (a : symmetricGrade (ι := ι) p) (b b' : symmetricGrade (ι := ι) q) :
    concatGrade a (b+b') = concatGrade a b + concatGrade a b' := by
  apply Subtype.ext
  apply (WithLp.ofLp_injective 2)
  funext u
  change symmetrize (appendTensor a.val.ofLp (fun v => b.val.ofLp v+b'.val.ofLp v)) u =
    symmetrize (appendTensor a.val.ofLp b.val.ofLp) u +
    symmetrize (appendTensor a.val.ofLp b'.val.ofLp) u
  simp only [symmetrize,appendTensor,mul_add,Finset.sum_add_distrib]

theorem concatGrade_smul_left (c : ℝ) (a : symmetricGrade (ι := ι) p) (b : symmetricGrade (ι := ι) q) :
    concatGrade (c • a) b = c • concatGrade a b := by
  apply Subtype.ext
  apply (WithLp.ofLp_injective 2)
  funext u
  change symmetrize (appendTensor (fun v => c*a.val.ofLp v) b.val.ofLp) u =
    c * symmetrize (appendTensor a.val.ofLp b.val.ofLp) u
  simp only [symmetrize,appendTensor,mul_assoc,← Finset.mul_sum]
  ring

theorem concatGrade_smul_right (c : ℝ) (a : symmetricGrade (ι := ι) p) (b : symmetricGrade (ι := ι) q) :
    concatGrade a (c • b) = c • concatGrade a b := by
  apply Subtype.ext
  apply (WithLp.ofLp_injective 2)
  funext u
  change symmetrize (appendTensor a.val.ofLp (fun v => c*b.val.ofLp v)) u =
    c * symmetrize (appendTensor a.val.ofLp b.val.ofLp) u
  simp only [symmetrize,appendTensor,mul_left_comm _ c,← Finset.mul_sum]

@[expose] noncomputable def concatGradeLinear :
    symmetricGrade (ι := ι) p →ₗ[ℝ] symmetricGrade (ι := ι) q →ₗ[ℝ] symmetricGrade (ι := ι) (p+q) where
  toFun a :=
    { toFun := concatGrade a
      map_add' := concatGrade_add_right a
      map_smul' := fun c b => concatGrade_smul_right c a b }
  map_add' a a' := LinearMap.ext fun b => concatGrade_add_left a a' b
  map_smul' c a := LinearMap.ext fun b => concatGrade_smul_left c a b

/-- Norm-one bilinear top product in each physical dimension. -/
noncomputable def concatGradeCLM :
    symmetricGrade (ι := ι) p →L[ℝ] symmetricGrade (ι := ι) q →L[ℝ] symmetricGrade (ι := ι) (p+q) :=
  concatGradeLinear.mkContinuous₂ 1 (fun a b => by
    change ‖concatGrade a b‖ ≤ 1 * ‖a‖ * ‖b‖
    rw [one_mul]
    exact norm_concatGrade_le a b)

#print axioms concatGradeCLM
end Green17.SymmetricChaos
