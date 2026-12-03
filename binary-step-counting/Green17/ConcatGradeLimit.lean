module
public import Green17.ConcatGradeBilinear
public import Green17.HilbertUltraRepresentatives

public section
open Filter
open scoped Topology
namespace Green17.SymmetricChaos

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p q : ℕ}

theorem concatGrade_dist_le (a a' : symmetricGrade (ι := ι) p)
    (b b' : symmetricGrade (ι := ι) q) :
    dist (concatGrade a b) (concatGrade a' b') ≤ dist a a' * ‖b‖ + ‖a'‖ * dist b b' := by
  have hl : concatGrade a b - concatGrade a' b = concatGrade (a-a') b := by
    change (concatGradeLinear (p := p) (q := q) a) b - (concatGradeLinear a') b =
      (concatGradeLinear (a-a')) b
    rw [map_sub]
    rfl
  have hr : concatGrade a' b - concatGrade a' b' = concatGrade a' (b-b') := by
    change concatGrade a' b - concatGrade a' b' = (concatGradeLinear a') (b-b')
    exact (map_sub (concatGradeLinear a') b b').symm
  calc
    _ ≤ dist (concatGrade a b) (concatGrade a' b) +
      dist (concatGrade a' b) (concatGrade a' b') := dist_triangle _ _ _
    _ ≤ _ := by
      simp only [dist_eq_norm,hl,hr]
      exact add_le_add (norm_concatGrade_le _ _) (norm_concatGrade_le _ _)

variable {I : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]

noncomputable abbrev GradeFamilies (d : ℕ) := HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) d)

noncomputable abbrev gradeClass (U : Ultrafilter I) (d : ℕ) (a : GradeFamilies ιs d) :
    GradeLimit ιs U d := HilbertUltra.familyClass _ U a

theorem concatClass_dist_le (U : Ultrafilter I)
    (a a' : GradeFamilies ιs p) (b b' : GradeFamilies ιs q) :
    dist (gradeClass ιs U (p+q) (concatFamilies ιs a b))
        (gradeClass ιs U (p+q) (concatFamilies ιs a' b')) ≤
      dist (gradeClass ιs U p a) (gradeClass ιs U p a') * ‖gradeClass ιs U q b‖ +
        ‖gradeClass ιs U p a'‖ * dist (gradeClass ιs U q b) (gradeClass ιs U q b') := by
  exact le_of_tendsto_of_tendsto
    (HilbertUltra.tendsto_dist_familyClass _ U (concatFamilies ιs a b) (concatFamilies ιs a' b'))
    (((HilbertUltra.tendsto_dist_familyClass _ U a a').mul (HilbertUltra.tendsto_norm_familyClass _ U b)).add
     ((HilbertUltra.tendsto_norm_familyClass _ U a').mul (HilbertUltra.tendsto_dist_familyClass _ U b b')))
    (.of_forall fun i => concatGrade_dist_le (a.val i) (a'.val i) (b.val i) (b'.val i))

theorem concatClass_eq_of_eq (U : Ultrafilter I)
    (a a' : GradeFamilies ιs p) (b b' : GradeFamilies ιs q)
    (ha : gradeClass ιs U p a = gradeClass ιs U p a')
    (hb : gradeClass ιs U q b = gradeClass ιs U q b') :
    gradeClass ιs U (p+q) (concatFamilies ιs a b) =
      gradeClass ιs U (p+q) (concatFamilies ιs a' b') := by
  apply dist_eq_zero.mp
  apply le_antisymm _ dist_nonneg
  simpa only [ha,hb,dist_self,zero_mul,mul_zero,add_zero] using concatClass_dist_le ιs U a a' b b'

/-- The top product on actual ultralimit grades is independent of the choice
of bounded physical representatives. -/
noncomputable def concatLimit (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (ιn : ℕ → Type*) [∀ i, Fintype (ιn i)] [∀ i, DecidableEq (ιn i)]
    (a : GradeLimit ιn U p) (b : GradeLimit ιn U q) : GradeLimit ιn U (p+q) :=
  let A := Classical.choose (HilbertUltra.familyClass_surjective (fun i => symmetricGrade (ι := ιn i) p) U hU a)
  let B := Classical.choose (HilbertUltra.familyClass_surjective (fun i => symmetricGrade (ι := ιn i) q) U hU b)
  gradeClass ιn U (p+q) (concatFamilies ιn A B)

theorem concatLimit_class (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (ιn : ℕ → Type*) [∀ i, Fintype (ιn i)] [∀ i, DecidableEq (ιn i)]
    (a : GradeFamilies ιn p) (b : GradeFamilies ιn q) :
    concatLimit U hU ιn (gradeClass ιn U p a) (gradeClass ιn U q b) =
      gradeClass ιn U (p+q) (concatFamilies ιn a b) := by
  unfold concatLimit
  apply concatClass_eq_of_eq
  · exact Classical.choose_spec (HilbertUltra.familyClass_surjective _ U hU _)
  · exact Classical.choose_spec (HilbertUltra.familyClass_surjective _ U hU _)

theorem concatLimit_dist_le (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (ιn : ℕ → Type*) [∀ i, Fintype (ιn i)] [∀ i, DecidableEq (ιn i)]
    (a a' : GradeLimit ιn U p) (b b' : GradeLimit ιn U q) :
    dist (concatLimit U hU ιn a b) (concatLimit U hU ιn a' b') ≤
      dist a a' * ‖b‖ + ‖a'‖ * dist b b' := by
  obtain ⟨A,rfl⟩ := HilbertUltra.familyClass_surjective (fun i => symmetricGrade (ι := ιn i) p) U hU a
  obtain ⟨A',rfl⟩ := HilbertUltra.familyClass_surjective (fun i => symmetricGrade (ι := ιn i) p) U hU a'
  obtain ⟨B,rfl⟩ := HilbertUltra.familyClass_surjective (fun i => symmetricGrade (ι := ιn i) q) U hU b
  obtain ⟨B',rfl⟩ := HilbertUltra.familyClass_surjective (fun i => symmetricGrade (ι := ιn i) q) U hU b'
  simpa only [concatLimit_class U hU] using concatClass_dist_le ιn U A A' B B'

theorem continuous_concatLimit (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (ιn : ℕ → Type*) [∀ i, Fintype (ιn i)] [∀ i, DecidableEq (ιn i)] :
    Continuous (fun ab : GradeLimit ιn U p × GradeLimit ιn U q => concatLimit U hU ιn ab.1 ab.2) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hf0 : Tendsto (fun y : GradeLimit ιn U p × GradeLimit ιn U q => y.1) (𝓝 x) (𝓝 x.1) :=
    continuous_fst.continuousAt
  have hg0 : Tendsto (fun y : GradeLimit ιn U p × GradeLimit ιn U q => y.2) (𝓝 x) (𝓝 x.2) :=
    continuous_snd.continuousAt
  have hf : Tendsto (fun y : GradeLimit ιn U p × GradeLimit ιn U q => dist y.1 x.1) (𝓝 x) (𝓝 0) := by
    simpa only [dist_self] using hf0.dist (tendsto_const_nhds (x := x.1))
  have hg : Tendsto (fun y : GradeLimit ιn U p × GradeLimit ιn U q => dist y.2 x.2) (𝓝 x) (𝓝 0) := by
    simpa only [dist_self] using hg0.dist (tendsto_const_nhds (x := x.2))
  have hz : Tendsto (fun y : GradeLimit ιn U p × GradeLimit ιn U q =>
      dist y.1 x.1 * ‖y.2‖ + ‖x.1‖ * dist y.2 x.2) (𝓝 x) (𝓝 0) := by
    simpa only [zero_mul,mul_zero,zero_add] using (hf.mul hg0.norm).add (hg.const_mul ‖x.1‖)
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) (.of_forall fun y => ?_) hz
  exact concatLimit_dist_le U hU ιn y.1 x.1 y.2 x.2

#print axioms continuous_concatLimit
#print axioms concatLimit_class
end Green17.SymmetricChaos
