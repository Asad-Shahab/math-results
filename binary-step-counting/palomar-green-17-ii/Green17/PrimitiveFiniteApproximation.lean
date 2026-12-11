module
public import Green17.PrimitiveFiniteForm

public section
open Filter WithLp MeasureTheory
open scoped Topology
namespace Green17.SymmetricChaos
open HermiteProduct

variable (U : Ultrafilter ℕ)
variable (ιn : ℕ → Type*) [∀ i, Fintype (ιn i)] [∀ i, DecidableEq (ιn i)]

@[expose] noncomputable def gradeChaos (d : ℕ) (i : ℕ) :
    symmetricGrade (ι := ιn i) d →ₗ[ℝ] ((ιn i → ℝ) →₂[std (ιn i)] ℝ) where
  toFun A := chaosL2 A.val.ofLp
  map_add' A B := chaosL2_add_arrays A.val.ofLp B.val.ofLp
  map_smul' c A := chaosL2_smul_array c A.val.ofLp

theorem gradeChaos_dist_le (d : ℕ) (i : ℕ)
    (A B : symmetricGrade (ι := ιn i) d) :
    dist (gradeChaos ιn d i A) (gradeChaos ιn d i B) ≤
      Real.sqrt (d.factorial : ℝ) * dist A B := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  change ‖chaosL2 (A-B).val.ofLp‖ ≤ _
  refine (norm_chaosL2_le _).trans_eq ?_
  rw [wordNorm_eq_toLp_norm]
  rfl

theorem primitive_tree_span_represented (d : ℕ) (x : GradeLimit ιn U d)
    (h : x ∈ primitiveTreeSpan U ιn d) :
    ∃ (A : GradeFamilies ιn d) (F : PrimitiveFiniteForm U ιn),
      gradeClass ιn U d A = x ∧ ∀ i, F.physical U ιn i = gradeChaos ιn d i (A.val i) := by
  let CL := HilbertUltra.familyClassLinear (fun i => symmetricGrade (ι := ιn i) d) U
  unfold primitiveTreeSpan at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨T,rfl⟩ := hx
    exact ⟨T.family U ιn,(T.layout U ιn).asForm U ιn,rfl,PrimitiveTopTree.asForm_physical U ιn T⟩
  | zero =>
    refine ⟨0,PrimitiveFiniteForm.zero U ιn,map_zero CL,fun i => ?_⟩
    rw [PrimitiveFiniteForm.zero_physical]
    exact (map_zero (gradeChaos ιn d i)).symm
  | add x y _ _ hx hy =>
    obtain ⟨A,F,hA,hF⟩ := hx
    obtain ⟨B,G,hB,hG⟩ := hy
    refine ⟨A+B,F.add U ιn G,?_,fun i => ?_⟩
    · exact (map_add CL A B).trans (congrArg₂ (·+·) hA hB)
    · rw [PrimitiveFiniteForm.add_physical,hF,hG]
      exact (map_add (gradeChaos ιn d i) (A.val i) (B.val i)).symm
  | smul c x _ hx =>
    obtain ⟨A,F,hA,hF⟩ := hx
    refine ⟨c • A,F.smul U ιn c,?_,fun i => ?_⟩
    · exact (map_smul CL c A).trans (congrArg (c • ·) hA)
    · rw [PrimitiveFiniteForm.smul_physical,hF]
      exact (map_smul (gradeChaos ιn d i) c (A.val i)).symm

/-- Each positive homogeneous feature has a finite primitive expression
within any prescribed tolerance on an ultrafilter-large set. -/
theorem exists_primitiveForm_approx_grade (hU : (U : Filter ℕ) ≤ atTop)
    (d : ℕ) (hd : 0 < d) (A : GradeFamilies ιn d) (ε : ℝ) (hε : 0 < ε) :
    ∃ F : PrimitiveFiniteForm U ιn, ∀ᶠ i in (U : Filter ℕ),
      dist (F.physical U ιn i) (gradeChaos ιn d i (A.val i)) ≤ ε := by
  have hK : 0 < Real.sqrt (d.factorial : ℝ) := Real.sqrt_pos.2 (by positivity)
  let δ := ε / Real.sqrt (d.factorial : ℝ)
  have hδ : 0 < δ := div_pos hε hK
  have hD := primitiveTreeSpan_dense U hU ιn d hd (gradeClass ιn U d A)
  change gradeClass ιn U d A ∈ ((primitiveTreeSpan U ιn d).topologicalClosure :
    Set (GradeLimit ιn U d)) at hD
  rw [Submodule.topologicalClosure_coe] at hD
  obtain ⟨x,hx,hnear⟩ := Metric.mem_closure_iff.1 hD δ hδ
  obtain ⟨B,F,hB,hF⟩ := primitive_tree_span_represented U ιn d x hx
  refine ⟨F,?_⟩
  have hlim := HilbertUltra.tendsto_dist_familyClass
    (fun i => symmetricGrade (ι := ιn i) d) U A B
  have hnear' : dist (gradeClass ιn U d A) (gradeClass ιn U d B) < δ := by rwa [hB]
  filter_upwards [hlim.eventually (gt_mem_nhds hnear')] with i hi
  rw [hF,dist_comm (gradeChaos ιn d i (B.val i))]
  refine (gradeChaos_dist_le ιn d i (A.val i) (B.val i)).trans ?_
  have hq : Real.sqrt (d.factorial : ℝ) * δ = ε := by
    dsimp [δ]
    field_simp
  exact (mul_le_mul_of_nonneg_left hi.le hK.le).trans_eq hq

#print axioms exists_primitiveForm_approx_grade
end Green17.SymmetricChaos
