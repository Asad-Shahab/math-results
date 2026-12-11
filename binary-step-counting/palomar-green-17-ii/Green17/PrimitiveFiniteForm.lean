module
public import Green17.PrimitiveTreeLayout
public import Green17.AmbientWickExpression

public section
open Filter MeasureTheory WithLp
open scoped BigOperators InnerProductSpace
namespace Green17.SymmetricChaos
open HermiteProduct

variable (U : Ultrafilter ℕ)
variable (ιn : ℕ → Type*) [∀ i, Fintype (ιn i)] [∀ i, DecidableEq (ιn i)]

/-- A finite combination of flat Wick words over a finite alphabet of
represented primitive families. The alphabet is not chosen globally. -/
structure PrimitiveFiniteForm where
  J : Type
  [finiteJ : Fintype J]
  [decidableJ : DecidableEq J]
  D : J → ℕ
  pos : ∀ j, 0 < D j
  B : ∀ j, GradeFamilies ιn (D j)
  primitive : ∀ j, gradeClass ιn U (D j) (B j) ∈
    (HilbertUltra.decomposables (lowerGradeGenerators ιn U (D j)))ᗮ
  terms : WickLinearCombination J

attribute [instance] PrimitiveFiniteForm.finiteJ PrimitiveFiniteForm.decidableJ

@[expose] noncomputable def PrimitiveFiniteForm.physical (F : PrimitiveFiniteForm U ιn) (i : ℕ) :
    (ιn i → ℝ) →₂[std (ιn i)] ℝ :=
  canonicalWickLinear ιn F.D F.B i F.terms

@[expose] noncomputable def PrimitiveFiniteForm.zero : PrimitiveFiniteForm U ιn where
  J := Fin 0
  D := Fin.elim0
  pos := fun j => Fin.elim0 j
  B := fun j => Fin.elim0 j
  primitive := fun j => Fin.elim0 j
  terms := []

theorem PrimitiveFiniteForm.zero_physical (i : ℕ) :
    (PrimitiveFiniteForm.zero U ιn).physical U ιn i = 0 := by
  rfl

noncomputable def PrimitiveFiniteForm.add (F G : PrimitiveFiniteForm U ιn) : PrimitiveFiniteForm U ιn where
  J := F.J ⊕ G.J
  D := Sum.elim F.D G.D
  pos := fun j => match j with
    | .inl j => F.pos j
    | .inr j => G.pos j
  B := joinedFamilies ιn F.D G.D F.B G.B
  primitive := fun j => match j with
    | .inl j => F.primitive j
    | .inr j => G.primitive j
  terms := wickTermsMap Sum.inl F.terms ++ wickTermsMap Sum.inr G.terms

theorem PrimitiveFiniteForm.add_physical (F G : PrimitiveFiniteForm U ιn) (i : ℕ) :
    (F.add U ιn G).physical U ιn i = F.physical U ιn i + G.physical U ιn i := by
  unfold PrimitiveFiniteForm.physical PrimitiveFiniteForm.add
  rw [canonicalWickLinear_append,canonicalWickLinear_map,canonicalWickLinear_map]
  rfl

noncomputable def PrimitiveFiniteForm.smul (c : ℝ) (F : PrimitiveFiniteForm U ιn) : PrimitiveFiniteForm U ιn :=
  {F with terms := F.terms.map fun (a,L) => (c*a,L)}

theorem canonicalWickLinear_smul_terms {J I : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
    (D : J → ℕ) (B : ∀ j, GradeFamilies ιs (D j)) (i : I) (c : ℝ) (L : WickLinearCombination J) :
    canonicalWickLinear ιs D B i (L.map fun (a,W) => (c*a,W)) =
      c • canonicalWickLinear ιs D B i L := by
  induction L with
  | nil => simp only [List.map_nil,canonicalWickLinear,smul_zero]
  | cons h L ih =>
    obtain ⟨a,W⟩ := h
    simp only [List.map_cons,canonicalWickLinear,ih,smul_add,mul_smul]

theorem PrimitiveFiniteForm.smul_physical (c : ℝ) (F : PrimitiveFiniteForm U ιn) (i : ℕ) :
    (F.smul U ιn c).physical U ιn i = c • F.physical U ιn i := by
  exact canonicalWickLinear_smul_terms ιn F.D F.B i c F.terms

theorem canonicalListWick_ofFn {J ι : Type*} [Fintype J] [Fintype ι] [DecidableEq ι]
    (D : J → ℕ) (A : ∀ j, (Fin (D j) → ι) → ℝ)
    (m : ℕ) (e : Fin m ≃ J) :
    canonicalListWickL2 D A (List.ofFn e) = canonicalWickL2 D A := by
  let b : Fin (List.ofFn e).length ≃ Fin m := finCongr List.length_ofFn
  have hb (j : Fin (List.ofFn e).length) : (List.ofFn e).get j = e (b j) := by simp [b, Fin.ext_iff]
  unfold canonicalListWickL2
  rw [← canonicalWickL2_equiv_to (b.trans e)]
  exact canonicalWickL2_degrees_congr (fun j => congrArg D (hb j)) _ _
    (fun j => transportArray_label A (hb j))

noncomputable def PrimitiveTreeLayout.asForm {d : ℕ} (L : PrimitiveTreeLayout U ιn d) :
    PrimitiveFiniteForm U ιn where
  J := L.J
  D := L.D
  pos := L.pos
  B := L.B
  primitive := L.primitive
  terms := [(1,List.ofFn (Fintype.equivFin L.J).symm)]

theorem PrimitiveTopTree.asForm_physical {d : ℕ} (T : PrimitiveTopTree U ιn d) (i : ℕ) :
    ((T.layout U ιn).asForm U ιn).physical U ιn i = chaosL2 (((T.family U ιn).val i).val.ofLp) := by
  rw [PrimitiveTopTree.chaosL2_eq_layout U ιn T i]
  unfold PrimitiveFiniteForm.physical PrimitiveTreeLayout.asForm
  simp only [canonicalWickLinear,one_smul,add_zero,canonicalListWick_ofFn]

#print axioms PrimitiveTopTree.asForm_physical
end Green17.SymmetricChaos
