module
public import Green17.WickResidualLabels

public section
open WithLp
open scoped BigOperators
namespace Green17.SymmetricChaos

variable {J : Type*} {d e : ℕ}

@[expose] def freshTag (tag : Fin e → J) (x : Fin (d+e)) : Unit ⊕ J :=
  Sum.elim (fun _ : Fin d => Sum.inl ()) (fun i => Sum.inr (tag i))
    (finSumFinEquiv.symm x)

@[simp] theorem freshTag_left (tag : Fin e → J) (i : Fin d) :
    freshTag tag (finSumFinEquiv (Sum.inl i : Fin d ⊕ Fin e)) = Sum.inl () := by
  simp [freshTag]

@[simp] theorem freshTag_right (tag : Fin e → J) (i : Fin e) :
    freshTag tag (finSumFinEquiv (Sum.inr i : Fin d ⊕ Fin e)) = Sum.inr (tag i) := by
  simp [freshTag]

@[expose] noncomputable def freshFiber (tag : Fin e → J) :
    Fin d ≃ {x : Fin (d+e) // freshTag tag x = Sum.inl ()} :=
  Equiv.ofBijective
    (fun i => ⟨finSumFinEquiv (Sum.inl i : Fin d ⊕ Fin e), freshTag_left tag i⟩)
    ⟨by
      intro i j h
      exact Sum.inl.inj (finSumFinEquiv.injective (congrArg Subtype.val h)), by
      intro x
      obtain ⟨z,hz⟩ := finSumFinEquiv.surjective x.val
      cases z with
      | inl i => exact ⟨i, Subtype.ext hz⟩
      | inr i => have h := x.property; rw [← hz, freshTag_right] at h; cases h⟩

@[expose] noncomputable def retainedFiber (tag : Fin e → J) (j : J) :
    {i // tag i = j} ≃ {x : Fin (d+e) // freshTag tag x = Sum.inr j} :=
  Equiv.ofBijective
    (fun i => ⟨finSumFinEquiv (Sum.inr i.val : Fin d ⊕ Fin e), by rw [freshTag_right, i.property]⟩)
    ⟨by
      intro i j h
      exact Subtype.ext (Sum.inr.inj (finSumFinEquiv.injective (congrArg Subtype.val h))), by
      intro x
      obtain ⟨z,hz⟩ := finSumFinEquiv.surjective x.val
      cases z with
      | inl i => have h := x.property; rw [← hz, freshTag_left] at h; cases h
      | inr i =>
        have h := x.property
        rw [← hz, freshTag_right] at h
        exact ⟨⟨i, Sum.inr.inj h⟩, Subtype.ext hz⟩⟩

@[expose] noncomputable def freshFactors {ι : Type*} (tag : Fin e → J)
    (A : (Fin d → ι) → ℝ) (B : (j : J) → ({x // tag x = j} → ι) → ℝ) :
    (j : Unit ⊕ J) → ({x : Fin (d+e) // freshTag tag x = j} → ι) → ℝ
  | .inl () => fun f => A (f ∘ freshFiber tag)
  | .inr j => fun f => B j (f ∘ retainedFiber tag j)

theorem appendTensor_eq_labeledFresh {ι : Type*} [Fintype J]
    (tag : Fin e → J) (A : (Fin d → ι) → ℝ)
    (B : (j : J) → ({x // tag x = j} → ι) → ℝ) :
    appendTensor A (labeledTensor tag B) = labeledTensor (freshTag tag) (freshFactors tag A B) := by
  funext z
  obtain ⟨⟨u,v⟩,rfl⟩ := appendWordEquiv.surjective z
  change appendTensor A (labeledTensor tag B) (appendWord u v) = _
  rw [appendTensor_appendWord]
  conv_rhs => rw [labeledTensor, Fintype.prod_sum_type]
  change A u * (∏ j, B j (fun x => v x.val)) =
    (∏ j : Unit, freshFactors tag A B (Sum.inl j) (fun x => appendWord u v x.val)) *
    ∏ j, freshFactors tag A B (Sum.inr j) (fun x => appendWord u v x.val)
  simp only [Fintype.prod_unique]
  congr 1
  · change A u = A (fun i => appendWord u v (finSumFinEquiv (Sum.inl i : Fin d ⊕ Fin e)))
    congr 1
    funext i
    simp [appendWord]
  · apply Finset.prod_congr rfl
    intro j _
    change B j (fun x => v x.val) =
      B j (fun x => appendWord u v (finSumFinEquiv (Sum.inr x.val : Fin d ⊕ Fin e)))
    congr 1
    funext x
    simp [appendWord]

#print axioms appendTensor_eq_labeledFresh
end Green17.SymmetricChaos
