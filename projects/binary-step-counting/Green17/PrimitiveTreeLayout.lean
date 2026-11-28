module
public import Green17.PrimitiveTreeSpan
public import Green17.WickJoinedLayout
public import Green17.SymmetrizeBlockProduct

public section
open Filter WithLp MeasureTheory
open scoped BigOperators InnerProductSpace
namespace Green17.SymmetricChaos
open HermiteProduct

variable (U : Ultrafilter ℕ)
variable (ιn : ℕ → Type*) [∀ i, Fintype (ιn i)] [∀ i, DecidableEq (ιn i)]

/-- Finite layout of the leaves of a physically homogeneous primitive tree. -/
structure PrimitiveTreeLayout (d : ℕ) where
  J : Type
  [finiteJ : Fintype J]
  [decidableJ : DecidableEq J]
  D : J → ℕ
  pos : ∀ j, 0 < D j
  B : ∀ j, GradeFamilies ιn (D j)
  primitive : ∀ j, gradeClass ιn U (D j) (B j) ∈
    (HilbertUltra.decomposables (lowerGradeGenerators ιn U (D j)))ᗮ
  tag : Fin d → J
  enumeration : ∀ j, Fin (D j) ≃ {x // tag x = j}

attribute [instance] PrimitiveTreeLayout.finiteJ PrimitiveTreeLayout.decidableJ

@[expose] def allSlotEquiv (d : ℕ) (j : Unit) : Fin d ≃ {x : Fin d // () = j} :=
  { toFun := fun x => ⟨x,Subsingleton.elim _ _⟩
    invFun := Subtype.val
    left_inv := fun _ => rfl
    right_inv := fun _ => Subtype.ext rfl }

@[expose] def joinedFamilies {J K : Type} (D : J → ℕ) (E : K → ℕ)
    (B : ∀ j, GradeFamilies ιn (D j)) (C : ∀ k, GradeFamilies ιn (E k)) :
    ∀ l, GradeFamilies ιn (Sum.elim D E l)
  | .inl j => B j
  | .inr k => C k

noncomputable def PrimitiveTreeLayout.tensor {d : ℕ} (L : PrimitiveTreeLayout U ιn d) (i : ℕ) :
    (Fin d → ιn i) → ℝ :=
  literalTensorOfArrays L.tag L.D L.enumeration (fun j => ((L.B j).val i).val.ofLp)

noncomputable def PrimitiveTreeLayout.join {p q : ℕ}
    (A : PrimitiveTreeLayout U ιn p) (B : PrimitiveTreeLayout U ιn q) :
    PrimitiveTreeLayout U ιn (p+q) where
  J := A.J ⊕ B.J
  D := Sum.elim A.D B.D
  pos := fun l => match l with
    | .inl j => A.pos j
    | .inr k => B.pos k
  B := joinedFamilies ιn A.D B.D A.B B.B
  primitive := fun l => match l with
    | .inl j => A.primitive j
    | .inr k => B.primitive k
  tag := joinedTag A.tag B.tag
  enumeration := joinedEnumeration A.tag B.tag A.D B.D A.enumeration B.enumeration

theorem PrimitiveTreeLayout.join_tensor {p q : ℕ}
    (A : PrimitiveTreeLayout U ιn p) (B : PrimitiveTreeLayout U ιn q) (i : ℕ) :
    (A.join U ιn B).tensor U ιn i = appendTensor (A.tensor U ιn i) (B.tensor U ιn i) := by
  unfold PrimitiveTreeLayout.tensor PrimitiveTreeLayout.join
  rw [appendTensor_literal_join]
  congr 1
  funext j
  cases j <;> rfl

noncomputable def PrimitiveTopTree.layout :
    {d : ℕ} → PrimitiveTopTree U ιn d → PrimitiveTreeLayout U ιn d
  | _,.leaf d hd A hA => {
      J := Unit
      D := fun _ => d
      pos := fun _ => hd
      B := fun _ => A
      primitive := fun _ => hA
      tag := fun _ => ()
      enumeration := allSlotEquiv d }
  | _,.join a b => (PrimitiveTopTree.layout a).join U ιn (PrimitiveTopTree.layout b)

theorem symmetrize_symmetric {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (A : (Fin d → ι) → ℝ) (hA : Symmetric A) : symmetrize A = A := by
  apply symmetric_array_pairing_ext (symmetric_symmetrize _) hA
  exact fun C hC => wordPairing_symmetrize_right hC A

theorem PrimitiveTopTree.family_eq_symmetrize_layout {d : ℕ}
    (T : PrimitiveTopTree U ιn d) (i : ℕ) :
    ((T.family U ιn).val i).val.ofLp = symmetrize ((T.layout U ιn).tensor U ιn i) := by
  induction T with
  | leaf d hd A hA =>
    have h : ((A.val i).val.ofLp) =
        literalTensorOfArrays (fun _ : Fin d => ()) (fun _ => d) (allSlotEquiv d)
          (fun _ => (A.val i).val.ofLp) := by
      funext x
      unfold literalTensorOfArrays labeledTensor
      rw [Fintype.prod_unique]
      rfl
    change (A.val i).val.ofLp = symmetrize
      (literalTensorOfArrays (fun _ : Fin d => ()) (fun _ => d) (allSlotEquiv d)
        (fun _ => (A.val i).val.ofLp))
    exact ((congrArg symmetrize h.symm).trans (symmetrize_symmetric _ (A.val i).property)).symm
  | join a b ha hb =>
    simp only [PrimitiveTopTree.family,PrimitiveTopTree.layout,PrimitiveTreeLayout.join_tensor]
    change symmetrize (appendTensor _ _) = _
    rw [ha,hb,symmetrize_append_symmetrize_blocks]

theorem PrimitiveTopTree.chaosL2_eq_layout {d : ℕ}
    (T : PrimitiveTopTree U ιn d) (i : ℕ) :
    chaosL2 (((T.family U ιn).val i).val.ofLp) =
      canonicalWickL2 (T.layout U ιn).D (fun j => (((T.layout U ιn).B j).val i).val.ofLp) := by
  rw [PrimitiveTopTree.family_eq_symmetrize_layout U ιn T i,chaosL2_symmetrize]
  exact chaosL2_literalTensor_eq_canonical _ _ _ _

#print axioms PrimitiveTopTree.chaosL2_eq_layout
end Green17.SymmetricChaos
