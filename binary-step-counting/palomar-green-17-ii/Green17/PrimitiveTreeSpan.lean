module
public import Green17.ConcatGradeLimitLinear
public import Green17.PrimitiveTopDensity

public section
open Filter Set
open scoped InnerProductSpace
namespace Green17.SymmetricChaos

variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
variable (ιn : ℕ → Type*) [∀ i, Fintype (ιn i)] [∀ i, DecidableEq (ιn i)]

/-- A finite binary top product of represented primitive factors. The tree
stores the summation of physical degrees in its index. -/
inductive PrimitiveTopTree : ℕ → Type _ where
  | leaf (d : ℕ) (hd : 0 < d) (A : GradeFamilies ιn d)
      (hA : gradeClass ιn U d A ∈ (HilbertUltra.decomposables (lowerGradeGenerators ιn U d))ᗮ) :
      PrimitiveTopTree d
  | join {p q : ℕ} : PrimitiveTopTree p → PrimitiveTopTree q → PrimitiveTopTree (p+q)

@[expose] noncomputable def PrimitiveTopTree.family :
    {d : ℕ} → PrimitiveTopTree U ιn d → GradeFamilies ιn d
  | _, .leaf _ _ a _ => a
  | _, .join a b => concatFamilies ιn (PrimitiveTopTree.family a) (PrimitiveTopTree.family b)

@[expose] noncomputable def PrimitiveTopTree.value {d : ℕ} (a : PrimitiveTopTree U ιn d) : GradeLimit ιn U d :=
  gradeClass ιn U d a.family

theorem PrimitiveTopTree.join_value {p q : ℕ}
    (a : PrimitiveTopTree U ιn p) (b : PrimitiveTopTree U ιn q) :
    (PrimitiveTopTree.join a b).value = concatLimit U hU ιn a.value b.value := by
  simpa only [PrimitiveTopTree.value,PrimitiveTopTree.family] using
    (concatLimit_class U hU ιn a.family b.family).symm

@[expose] noncomputable def primitiveTreeSpan (d : ℕ) : Submodule ℝ (GradeLimit ιn U d) :=
  Submodule.span ℝ (Set.range (PrimitiveTopTree.value (U := U) (ιn := ιn) (d := d)))

theorem primitiveTreeSpan_concat (p q : ℕ)
    (a : GradeLimit ιn U p) (b : GradeLimit ιn U q)
    (ha : a ∈ primitiveTreeSpan U ιn p) (hb : b ∈ primitiveTreeSpan U ιn q) :
    concatLimit U hU ιn a b ∈ primitiveTreeSpan U ιn (p+q) := by
  let F := concatLimitLinear U hU ιn (p := p) (q := q)
  let S := primitiveTreeSpan U ιn (p+q)
  have hleft (y : PrimitiveTopTree U ιn q) :
      F a y.value ∈ S := by
    let L := F.flip y.value
    have hle : primitiveTreeSpan U ιn p ≤ S.comap L := by
      apply Submodule.span_le.2
      rintro _ ⟨x,rfl⟩
      change concatLimit U hU ιn x.value y.value ∈ S
      rw [← PrimitiveTopTree.join_value U hU ιn x y]
      exact Submodule.subset_span ⟨PrimitiveTopTree.join x y,rfl⟩
    exact hle ha
  have hle : primitiveTreeSpan U ιn q ≤ S.comap (F a) := by
    apply Submodule.span_le.2
    rintro _ ⟨y,rfl⟩
    exact hleft y
  exact hle hb

include hU in
/-- Finite top products of primitives span a dense submodule in each
positive physical degree. -/
theorem primitiveTreeSpan_dense (d : ℕ) (hd : 0 < d) (v : GradeLimit ιn U d) :
    v ∈ (primitiveTreeSpan U ιn d).topologicalClosure := by
  apply primitive_stable_submodules_dense U hU ιn (primitiveTreeSpan U ιn) ?_ ?_ d hd v
  · intro e he a ha
    obtain ⟨A,rfl⟩ := HilbertUltra.familyClass_surjective _ U hU a
    exact Submodule.subset_span ⟨PrimitiveTopTree.leaf e he A ha,rfl⟩
  · exact fun p q _ _ => primitiveTreeSpan_concat U hU ιn p q

#print axioms primitiveTreeSpan_dense
end Green17.SymmetricChaos
