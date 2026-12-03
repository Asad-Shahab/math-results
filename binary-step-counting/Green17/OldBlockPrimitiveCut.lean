module
public import Green17.ArbitraryCutNorm

public section
open Filter Matrix WithLp
open scoped BigOperators Topology Matrix.Norms.L2Operator InnerProductSpace
namespace Green17.SymmetricChaos
open Green17.Flattening

abbrev PrefixFiber {q d : ℕ} (P : Fin (q+d) → Prop) := {i : Fin q // prefixPred P i}
abbrev SuffixFiber {q d : ℕ} (P : Fin (q+d) → Prop) := {j : Fin d // suffixPred P j}

@[expose] def restrictedSlotEquiv {q d : ℕ} (P : Fin (q+d) → Prop) :
    PrefixFiber P ⊕ SuffixFiber P ≃ {k // P k} :=
  Equiv.subtypeSum.symm.trans (sumCutEquiv P)

@[expose] def restrictedSlotOrder {q d p r : ℕ} (P : Fin (q+d) → Prop)
    (e : Fin p ≃ PrefixFiber P) (f : Fin r ≃ SuffixFiber P) :
    Fin (p+r) ≃ {k // P k} :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr e f).trans (restrictedSlotEquiv P))

theorem appendRestricted_relabel {q d p r : ℕ} {ι : Type*} (P : Fin (q+d) → Prop)
    (e : Fin p ≃ PrefixFiber P) (f : Fin r ≃ SuffixFiber P)
    (u : PrefixFiber P → ι) (v : SuffixFiber P → ι) :
    appendRestricted P u v =
      (appendWord (u ∘ e) (v ∘ f)) ∘ (restrictedSlotOrder P e f).symm := by
  funext k
  obtain ⟨z,rfl⟩ := (restrictedSlotEquiv P).surjective k
  cases z with
  | inl i =>
    have h : restrictedSlotOrder P e f (finSumFinEquiv (Sum.inl (e.symm i) : Fin p ⊕ Fin r)) =
        restrictedSlotEquiv P (Sum.inl i) := by simp [restrictedSlotOrder]
    simp only [appendRestricted, restrictedSlotEquiv, Equiv.trans_apply, Equiv.symm_apply_apply] 
    change u i = appendWord (u ∘ e) (v ∘ f) ((restrictedSlotOrder P e f).symm
      (restrictedSlotEquiv P (Sum.inl i)))
    rw [← h, Equiv.symm_apply_apply]
    simp [appendWord]
  | inr j =>
    have h : restrictedSlotOrder P e f (finSumFinEquiv (Sum.inr (f.symm j) : Fin p ⊕ Fin r)) =
        restrictedSlotEquiv P (Sum.inr j) := by simp [restrictedSlotOrder]
    simp only [appendRestricted, restrictedSlotEquiv, Equiv.trans_apply, Equiv.symm_apply_apply] 
    change v j = appendWord (u ∘ e) (v ∘ f) ((restrictedSlotOrder P e f).symm
      (restrictedSlotEquiv P (Sum.inr j)))
    rw [← h, Equiv.symm_apply_apply]
    simp [appendWord]

theorem leftBlockMatrix_reindex {q d p r : ℕ} {ι : Type*} (P : Fin (q+d) → Prop)
    (e : Fin p ≃ PrefixFiber P) (f : Fin r ≃ SuffixFiber P)
    (A : ({k // P k} → ι) → ℝ) :
    leftBlockMatrix P A =
      reindexMatrix (Equiv.arrowCongr e.symm (Equiv.refl ι))
        (Equiv.arrowCongr f.symm (Equiv.refl ι))
        (flatten (p := p) (r := r) (fun z => A (z ∘ (restrictedSlotOrder P e f).symm))) := by
  funext u v
  change A (appendRestricted P u v) =
    A ((appendWord (u ∘ e) (v ∘ f)) ∘ (restrictedSlotOrder P e f).symm)
  rw [appendRestricted_relabel]

theorem leftBlockMatrix_norm_of_symmetric {q d p r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Fin (q+d) → Prop) [DecidablePred P]
    (e : Fin p ≃ PrefixFiber P) (f : Fin r ≃ SuffixFiber P)
    (g : Fin (p+r) ≃ {k // P k}) (A : (Fin (p+r) → ι) → ℝ) (hA : Symmetric A) :
    ‖leftBlockMatrix P (fun z => A (z ∘ g))‖ = ‖flatten (p := p) (r := r) A‖ := by
  rw [leftBlockMatrix_reindex P e f, opNorm_reindex]
  have h : (fun z => A ((z ∘ (restrictedSlotOrder P e f).symm) ∘ g)) = A := by
    funext z
    exact hA z (g.trans (restrictedSlotOrder P e f).symm)
  rw [h]

/-- An old factor comes with its own enumeration; the operator norm of any
literal proper slot cut still tends to zero for a primitive old factor. -/
theorem primitive_tendsto_leftBlock
    {I : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
    (U : Ultrafilter I) {q d D : ℕ} (P : Fin (q+d) → Prop) [DecidablePred P]
    (ha : ∃ i : Fin q, prefixPred P i) (hb : ∃ i : Fin d, suffixPred P i)
    (g : Fin D ≃ {k // P k})
    (A : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) D))
    (hA : HilbertUltra.familyClass _ U A ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U D))ᗮ) :
    Tendsto (fun i => ‖leftBlockMatrix P (fun z => (A.val i).val.ofLp (z ∘ g))‖)
      (U : Filter I) (𝓝 0) := by
  let p := Fintype.card (PrefixFiber P)
  let r := Fintype.card (SuffixFiber P)
  have hp : 0 < p := Fintype.card_pos_iff.mpr (by rcases ha with ⟨a,ha⟩; exact ⟨⟨a,ha⟩⟩)
  have hr : 0 < r := Fintype.card_pos_iff.mpr (by rcases hb with ⟨b,hb⟩; exact ⟨⟨b,hb⟩⟩)
  have hcard := Fintype.card_congr ((restrictedSlotEquiv P).trans g.symm)
  have hd : p + r = D := by simpa [p,r,Fintype.card_sum] using hcard
  let e : Fin p ≃ PrefixFiber P := Fintype.equivOfCardEq (Fintype.card_fin p)
  let f : Fin r ≃ SuffixFiber P := Fintype.equivOfCardEq (Fintype.card_fin r)
  subst D
  have hn := primitive_grade_tendsto_flatten_zero ιs U hp hr A hA
  convert hn using 1
  funext i
  exact leftBlockMatrix_norm_of_symmetric P e f g (A.val i).val.ofLp (A.val i).property

#print axioms primitive_tendsto_leftBlock
end Green17.SymmetricChaos
