module
public import Green17.TernaryLimitRotation
public import Green17.RoleCatalogueCovariance

public section
open Filter Matrix WithLp
open scoped Topology InnerProductSpace BigOperators Matrix.Norms.L2Operator
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.HilbertUltra

@[expose] def roleRotationPower (j l : Fin 3) : ℕ :=
  if j=l then 0 else if l=j+1 then 1 else 5

@[expose] noncomputable def roleDamping (j l : Fin 3) (d : ℕ) : ℝ :=
  if j=l then 1 else (1/2)^d

variable {A : Type*} [Fintype A] [DecidableEq A]

theorem ternaryRoleSite_wordGram_pow (j l : Fin 3) (d : ℕ) :
    wordTensor ((ternaryRoleSite A j)ᵀ * ternaryRoleSite A l) d =
      (roleDamping j l d) • wordTensor ((ternarySiteRotation A) ^ roleRotationPower j l) d := by
  rw [ternaryRoleSite_wordGram]
  by_cases h : j=l
  · simp [h,roleDamping,roleRotationPower,wordTensor_one]
  by_cases g : l=j+1
  · simp [h,g,roleDamping,roleRotationPower]
  · simp [h,g,roleDamping,roleRotationPower,wordTensor_transpose,ternarySiteRotation_transpose_pow]

theorem ternaryRoleSite_crossInner (j l : Fin 3) (d : ℕ)
    (a b : symmetricGrade (ι := A × Fin 2) d) :
    ⟪roleTensorGrade (ternaryRoleSite A j) a, roleTensorGrade (ternaryRoleSite A l) b⟫_ℝ =
      roleDamping j l d * ⟪a, (roleTensorGradeOperator (ternarySiteRotation A) d ^ roleRotationPower j l) b⟫_ℝ := by
  rw [roleTensorGrade_crossInner,ternaryRoleSite_wordGram_pow,
    Matrix.smul_mulVec,dotProduct_smul,← roleTensorGradeOperator_pow]
  congr 1
  change _ = inner ℝ a.val (toLp 2 (wordTensor ((ternarySiteRotation A)^roleRotationPower j l) d *ᵥ b.val.ofLp))
  simp only [PiLp.inner_apply,Real.inner_apply]
  rfl

variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]

@[expose] noncomputable def ternaryRoleImage (j : Fin 3) {d : ℕ} (a : GradeFamilies (fun i => S i × Fin 2) d) :
    GradeFamilies (fun i => S i × ternaryPhaseSupport) d :=
  roleTensorFamilies (fun i => S i × Fin 2) (fun i => S i × ternaryPhaseSupport)
    (fun i => ternaryRoleSite (S i) j) zero_le_one
    (fun i => roleMatrix_opNorm_le_one _ (ternaryRoleSite_isometry (S := S i) j)) a

theorem ternaryLimitRole_crossInner (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (j l : Fin 3) (d : ℕ) (a b : GradeFamilies (fun i => S i × Fin 2) d) :
    ⟪gradeClass _ U d (ternaryRoleImage S j a),gradeClass _ U d (ternaryRoleImage S l b)⟫_ℝ =
      roleDamping j l d *
        ⟪gradeClass _ U d a, (ternaryLimitRotation S U d ^ roleRotationPower j l) (gradeClass _ U d b)⟫_ℝ := by
  let E := ternaryRoleGrade S d
  let k := roleRotationPower j l
  let T (i : ℕ) := (ternaryRotationFamily S d i)^k
  let L := limitOperator E E U T 1 (ternaryRotationFamily_pow_bound S d k)
  have hL : (ternaryLimitRotation S U d)^k = L := ternaryLimitRotation_pow S U hU d k
  rw [show (ternaryLimitRotation S U d)^roleRotationPower j l = L from hL]
  have h1 := HilbertUltra.tendsto_inner_familyClass _ U (ternaryRoleImage S j a) (ternaryRoleImage S l b)
  have h2 := HilbertUltra.tendsto_inner_limitOperator E E U T 1
    (ternaryRotationFamily_pow_bound S d k) b a
  have hf (i : ℕ) : ⟪(ternaryRoleImage S j a).val i,(ternaryRoleImage S l b).val i⟫_ℝ =
      roleDamping j l d * ⟪T i (b.val i),a.val i⟫_ℝ := by
    exact (ternaryRoleSite_crossInner j l d (a.val i) (b.val i)).trans
      (congrArg (roleDamping j l d * ·) (real_inner_comm (T i (b.val i)) (a.val i)))
  simp_rw [hf] at h1
  exact (tendsto_nhds_unique h1 (h2.const_mul _)).trans
    (congrArg (roleDamping j l d * ·) (real_inner_comm (gradeClass _ U d a) (L (gradeClass _ U d b))))

#print axioms ternaryLimitRole_crossInner
end Green17.PhaseHaar
