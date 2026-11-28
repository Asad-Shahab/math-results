module
public import Green17.CanonicalWickTensor

public section
open scoped BigOperators
namespace Green17.SymmetricChaos
variable {J K ι : Type*} [Fintype J] [Fintype K] {p q : ℕ}

@[expose] def joinedTag (a : Fin p → J) (b : Fin q → K) (x : Fin (p+q)) : J ⊕ K :=
  Sum.elim (Sum.inl ∘ a) (Sum.inr ∘ b) (finSumFinEquiv.symm x)

@[simp] theorem joinedTag_left (a : Fin p → J) (b : Fin q → K) (x : Fin p) :
    joinedTag a b (finSumFinEquiv (Sum.inl x : Fin p ⊕ Fin q)) = .inl (a x) := by simp [joinedTag]

@[simp] theorem joinedTag_right (a : Fin p → J) (b : Fin q → K) (x : Fin q) :
    joinedTag a b (finSumFinEquiv (Sum.inr x : Fin p ⊕ Fin q)) = .inr (b x) := by simp [joinedTag]

@[expose] noncomputable def joinedFiberL (a : Fin p → J) (b : Fin q → K) (j : J) :
    {x // a x = j} ≃ {x // joinedTag a b x = Sum.inl j} :=
  Equiv.ofBijective (fun x => ⟨finSumFinEquiv (Sum.inl x.val : Fin p ⊕ Fin q),
    by rw [joinedTag_left,x.property]⟩) ⟨by
      intro x y h
      exact Subtype.ext (Sum.inl.inj (finSumFinEquiv.injective (congrArg Subtype.val h))), by
      intro x
      obtain ⟨z,hz⟩ := finSumFinEquiv.surjective x.val
      have h := x.property
      rw [← hz] at h
      cases z with
      | inl t => rw [joinedTag_left] at h; exact ⟨⟨t,Sum.inl.inj h⟩,Subtype.ext hz⟩
      | inr t => rw [joinedTag_right] at h; cases h⟩

@[expose] noncomputable def joinedFiberR (a : Fin p → J) (b : Fin q → K) (k : K) :
    {x // b x = k} ≃ {x // joinedTag a b x = Sum.inr k} :=
  Equiv.ofBijective (fun x => ⟨finSumFinEquiv (Sum.inr x.val : Fin p ⊕ Fin q),
    by rw [joinedTag_right,x.property]⟩) ⟨by
      intro x y h
      exact Subtype.ext (Sum.inr.inj (finSumFinEquiv.injective (congrArg Subtype.val h))), by
      intro x
      obtain ⟨z,hz⟩ := finSumFinEquiv.surjective x.val
      have h := x.property
      rw [← hz] at h
      cases z with
      | inr t => rw [joinedTag_right] at h; exact ⟨⟨t,Sum.inr.inj h⟩,Subtype.ext hz⟩
      | inl t => rw [joinedTag_left] at h; cases h⟩

@[expose] noncomputable def joinedEnumeration (a : Fin p → J) (b : Fin q → K)
    (D : J → ℕ) (E : K → ℕ)
    (ea : ∀ j, Fin (D j) ≃ {x // a x = j}) (eb : ∀ k, Fin (E k) ≃ {x // b x = k}) :
    ∀ l, Fin (Sum.elim D E l) ≃ {x // joinedTag a b x = l}
  | .inl j => (ea j).trans (joinedFiberL a b j)
  | .inr k => (eb k).trans (joinedFiberR a b k)

@[expose] def joinedArrays {D : J → ℕ} {E : K → ℕ}
    (A : ∀ j, (Fin (D j) → ι) → ℝ) (B : ∀ k, (Fin (E k) → ι) → ℝ) :
    ∀ l, (Fin (Sum.elim D E l) → ι) → ℝ
  | .inl j => A j
  | .inr k => B k

theorem appendTensor_literal_join (a : Fin p → J) (b : Fin q → K)
    (D : J → ℕ) (E : K → ℕ)
    (ea : ∀ j, Fin (D j) ≃ {x // a x = j}) (eb : ∀ k, Fin (E k) ≃ {x // b x = k})
    (A : ∀ j, (Fin (D j) → ι) → ℝ) (B : ∀ k, (Fin (E k) → ι) → ℝ) :
    appendTensor (literalTensorOfArrays a D ea A) (literalTensorOfArrays b E eb B) =
      literalTensorOfArrays (joinedTag a b) (Sum.elim D E) (joinedEnumeration a b D E ea eb) (joinedArrays A B) := by
  funext z
  obtain ⟨⟨u,v⟩,rfl⟩ := appendWordEquiv.surjective z
  change appendTensor _ _ (appendWord u v) = _
  rw [appendTensor_appendWord]
  simp only [literalTensorOfArrays,labeledTensor,Fintype.prod_sum_type]
  congr 1
  · apply Finset.prod_congr rfl
    intro j _
    change A j (fun x => u (ea j x).val) = A j
      (fun x => appendWord u v (finSumFinEquiv (Sum.inl (ea j x).val : Fin p ⊕ Fin q)))
    congr 1
    funext x
    simp [appendWord]
  · apply Finset.prod_congr rfl
    intro k _
    change B k (fun x => v (eb k x).val) = B k
      (fun x => appendWord u v (finSumFinEquiv (Sum.inr (eb k x).val : Fin p ⊕ Fin q)))
    congr 1
    funext x
    simp [appendWord]

#print axioms appendTensor_literal_join
end Green17.SymmetricChaos
