module
public import Green17.SymmetricGradeUltra

/-! Orthogonality to actual lower-grade tensor products forces each proper
flattening of a represented primitive to vanish. -/
public section
open WithLp Filter
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace
namespace Green17.SymmetricChaos

variable {I : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]

@[expose] noncomputable def symmetrizeFamilies {d : ℕ}
    (X : HilbertUltra.boundedFamilies (fun i => EuclideanSpace ℝ (Fin d → ιs i))) :
    HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) d) :=
  ⟨fun i => ⟨toLp 2 (symmetrize (X.val i).ofLp),symmetric_symmetrize _⟩,by
    obtain ⟨C,hC⟩ := X.property
    refine ⟨C,fun i => ?_⟩
    change ‖toLp 2 (symmetrize (X.val i).ofLp)‖ ≤ C
    rw [← wordNorm_eq_toLp_norm]
    refine (wordNorm_symmetrize_le _).trans ?_
    rw [wordNorm_eq_toLp_norm]
    exact hC i⟩

theorem primitive_grade_tendsto_flatten_zero (U : Ultrafilter I) {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q)
    (X : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (p+q)))
    (hX : HilbertUltra.familyClass _ U X ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (p+q)))ᗮ) :
    Tendsto (fun i => ‖flatten (X.val i).val.ofLp‖) (U : Filter I) (𝓝 0) := by
  obtain ⟨C,hC⟩ := X.property
  have hw : ∀ i, wordNorm (X.val i).val.ofLp ≤ C := by
    intro i
    rw [wordNorm_eq_toLp_norm]
    exact hC i
  apply tendsto_flatten_zero_of_tensorPairings U _ (fun i => (X.val i).property) C hw
  intro B D
  let b := symmetrizeFamilies ιs B
  let d := symmetrizeFamilies ιs D
  let Y := concatFamilies ιs b d
  have hY : HilbertUltra.familyClass _ U Y ∈ lowerGradeGenerators ιs U (p+q) :=
    ⟨p,q,rfl,hp,hq,b,d,rfl⟩
  have hz := HilbertUltra.primitive_inner_generator_zero _ hX hY
  have h := HilbertUltra.tendsto_inner_familyClass _ U Y X
  rw [hz] at h
  convert h using 1
  funext i
  have hA : Symmetric (X.val i).val.ofLp := (X.val i).property
  have h' : ⟪Y.val i,X.val i⟫_ℝ =
      wordPairing (X.val i).val.ofLp
        (symmetrize (appendTensor (symmetrize (B.val i).ofLp) (symmetrize (D.val i).ofLp))) := by
    change inner ℝ (toLp 2 _) ((X.val i).val) = _
    rw [real_inner_comm,PiLp.inner_apply]
    simp only [Real.inner_apply,wordPairing]
    rfl
  rw [h']
  simp only [wordPairing_symmetrize_right hA,wordPairing_appendTensor_symmetrize_blocks hA]

#print axioms primitive_grade_tendsto_flatten_zero
end Green17.SymmetricChaos
