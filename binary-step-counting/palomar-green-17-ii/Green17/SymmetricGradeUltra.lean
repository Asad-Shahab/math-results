module
public import Green17.PrimitiveFlattenLimit
public import Green17.PrimitiveHilbertSplit

/-! The actual homogeneous coefficient grades are symmetric Euclidean
subspaces, with one Hilbert ultraproduct per degree. -/
public section
open WithLp Filter
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos

variable {ι : Type*} [Fintype ι] {p q : ℕ}

@[expose] def symmetricGrade (d : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin d → ι)) where
  carrier := {a | Symmetric a.ofLp}
  zero_mem' := by intro _ _; rfl
  add_mem' := by
    intro a b ha hb u σ
    change a.ofLp (u ∘ σ) + b.ofLp (u ∘ σ) = a.ofLp u + b.ofLp u
    rw [ha u σ,hb u σ]
  smul_mem' := by
    intro c a ha u σ
    change c * a.ofLp (u ∘ σ) = c * a.ofLp u
    rw [ha u σ]

@[expose] noncomputable def concatGrade [DecidableEq ι]
    (a : symmetricGrade (ι := ι) p) (b : symmetricGrade (ι := ι) q) :
    symmetricGrade (ι := ι) (p+q) :=
  ⟨toLp 2 (symmetrize (appendTensor a.val.ofLp b.val.ofLp)),symmetric_symmetrize _⟩

theorem wordNorm_appendTensor (a : (Fin p → ι) → ℝ) (b : (Fin q → ι) → ℝ) :
    wordNorm (appendTensor a b) = wordNorm a * wordNorm b := by
  unfold wordNorm
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _),Finset.sum_mul_sum]
  congr 1
  calc
    _ = ∑ uv : (Fin p → ι) × (Fin q → ι), (a uv.1)^2 * (b uv.2)^2 := by
      let e := appendWordEquiv (ι := ι) (d := p) (e := q)
      symm
      apply Fintype.sum_equiv e
      intro u
      simp [appendTensor,e,mul_pow]
    _ = _ := Fintype.sum_prod_type _

theorem norm_concatGrade_le [DecidableEq ι] (a : symmetricGrade (ι := ι) p)
    (b : symmetricGrade (ι := ι) q) :
    ‖concatGrade a b‖ ≤ ‖a‖*‖b‖ := by
  change ‖toLp 2 (symmetrize (appendTensor a.val.ofLp b.val.ofLp))‖ ≤ ‖a.val‖*‖b.val‖
  rw [← wordNorm_eq_toLp_norm]
  refine (wordNorm_symmetrize_le _).trans ?_
  rw [wordNorm_appendTensor,wordNorm_eq_toLp_norm,wordNorm_eq_toLp_norm]

section Varying
variable {I : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]

abbrev GradeLimit (U : Ultrafilter I) (d : ℕ) :=
  HilbertUltra.HilbertLimit (fun i => symmetricGrade (ι := ιs i) d) U

@[expose] noncomputable def concatFamilies
    (a : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) p))
    (b : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) q)) :
    HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (p+q)) :=
  ⟨fun i => concatGrade (a.val i) (b.val i),by
    obtain ⟨M,hM⟩ := a.property
    obtain ⟨N,hN⟩ := b.property
    refine ⟨max M 0*max N 0,fun i => (norm_concatGrade_le _ _).trans ?_⟩
    exact mul_le_mul ((hM i).trans (le_max_left _ _)) ((hN i).trans (le_max_left _ _))
      (norm_nonneg _) (le_max_right _ _)⟩

/-- Generators used for the closed decomposable part at grade d. -/
@[expose] def lowerGradeGenerators (U : Ultrafilter I) (d : ℕ) : Set (GradeLimit ιs U d) :=
  {v | ∃ (p q : ℕ) (hd : p+q = d), 0 < p ∧ 0 < q ∧
    ∃ (a : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) p))
      (b : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) q)),
      v = hd ▸ HilbertUltra.familyClass _ U (concatFamilies ιs a b)}

theorem grade_split (U : Ultrafilter I) (d : ℕ) (v : GradeLimit ιs U d) :
    ∃ x ∈ HilbertUltra.decomposables (lowerGradeGenerators ιs U d),
      ∃ y ∈ (HilbertUltra.decomposables (lowerGradeGenerators ιs U d))ᗮ,
      v = x+y := HilbertUltra.split_primitive_decomposable _ _

end Varying
#print axioms norm_concatGrade_le
#print axioms grade_split
end Green17.SymmetricChaos
