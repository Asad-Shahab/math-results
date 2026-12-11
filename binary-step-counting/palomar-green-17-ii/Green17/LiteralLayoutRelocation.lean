module
public import Green17.LiteralBlockSplit

public section
open Filter
open scoped BigOperators Topology Matrix.Norms.L2Operator
namespace Green17.SymmetricChaos

variable {q d : ℕ} {J : Type*} [Fintype J] [DecidableEq J]

abbrev EqualGrade (tag : Fin (q+d) → J) :=
  {j : J // Fintype.card {x // tag x = j} = d}

theorem block_compl_card (tag : Fin (q+d) → J) (j : EqualGrade tag) :
    Fintype.card {x // tag x ≠ j.val} = q := by
  have h := Fintype.card_congr (Equiv.sumCompl (fun x => tag x = j.val))
  rw [Fintype.card_sum, Fintype.card_fin] at h
  have h' : Fintype.card {x // tag x = j.val} +
      Fintype.card {x // tag x ≠ j.val} = q+d := h
  rw [j.property] at h'
  omega

@[expose] noncomputable def relocateBlock (tag : Fin (q+d) → J) (j : EqualGrade tag) :
    CutPerm (fun x => tag x = j.val) (@suffixSlot q d) :=
  cutPermEquiv.symm
    ((Fintype.equivOfCardEq (j.property.trans (Fintype.card_fin d).symm)).trans suffixEquiv,
     (Fintype.equivOfCardEq ((block_compl_card tag j).trans (Fintype.card_fin q).symm)).trans prefixEquiv)

@[expose] noncomputable def reloc (tag : Fin (q+d) → J) : EqualGrade tag → Equiv.Perm (Fin (q+d)) :=
  fun j => (relocateBlock tag j).val

theorem reloc_iff (tag : Fin (q+d) → J) (j : EqualGrade tag) (x : Fin (q+d)) :
    tag x = j.val ↔ suffixSlot (q := q) (r := d) (reloc tag j x) := (relocateBlock tag j).property x

theorem reloc_disjoint (hd : 0 < d) (tag : Fin (q+d) → J)
    {i j : EqualGrade tag} (hij : i ≠ j) (σ : Equiv.Perm (Fin (q+d))) :
    ¬ (WholeCut (reloc tag i) σ ∧ WholeCut (reloc tag j) σ) := by
  rintro ⟨hi,hj⟩
  let x : Fin (q+d) := σ.symm (finSumFinEquiv (Sum.inr (⟨0,hd⟩ : Fin d) : Fin q ⊕ Fin d))
  have hx : suffixSlot (q := q) (r := d) (σ x) := by
    change suffixSlot (σ (σ.symm (finSumFinEquiv (Sum.inr (⟨0,hd⟩ : Fin d) : Fin q ⊕ Fin d))))
    rw [Equiv.apply_symm_apply]
    exact suffixSlot_inr _
  have h₁ := (reloc_iff tag i x).mpr ((hi x).mpr hx)
  have h₂ := (reloc_iff tag j x).mpr ((hj x).mpr hx)
  exact hij (Subtype.ext (h₁.symm.trans h₂))

@[expose] def permutedTag (tag : Fin (q+d) → J) (σ : Equiv.Perm (Fin (q+d))) : Fin (q+d) → J :=
  fun x => tag (σ.symm x)

@[expose] def permutedFiber (tag : Fin (q+d) → J) (σ : Equiv.Perm (Fin (q+d))) (j : J) :
    {x // tag x = j} ≃ {x // permutedTag tag σ x = j} :=
  σ.subtypeEquiv fun x => by simp [permutedTag]

@[expose] def permutedFactors {ι : Type*} {tag : Fin (q+d) → J}
    (F : (j : J) → ({x // tag x = j} → ι) → ℝ) (σ : Equiv.Perm (Fin (q+d))) :
    (j : J) → ({x // permutedTag tag σ x = j} → ι) → ℝ :=
  fun j u => F j (u ∘ permutedFiber tag σ j)

omit [DecidableEq J] in
theorem labeledTensor_permute {ι : Type*} (tag : Fin (q+d) → J)
    (F : (j : J) → ({x // tag x = j} → ι) → ℝ)
    (σ : Equiv.Perm (Fin (q+d))) (z : Fin (q+d) → ι) :
    labeledTensor tag F (z ∘ σ) = labeledTensor (permutedTag tag σ) (permutedFactors F σ) z := by
  unfold labeledTensor permutedFactors
  rfl

theorem unmatched_no_label (tag : Fin (q+d) → J) (σ : Equiv.Perm (Fin (q+d)))
    (hσ : σ ∈ unmatchedPerms (reloc tag)) :
    ¬ ∃ j, ∀ x, permutedTag tag σ x = j ↔ suffixSlot (q := q) (r := d) x := by
  rintro ⟨j,hj⟩
  have e : {x // tag x = j} ≃ {x // suffixSlot (q := q) (r := d) x} :=
    (permutedFiber tag σ j).trans (Equiv.subtypeEquiv (Equiv.refl _) (fun x => hj x))
  have hc : Fintype.card {x // tag x = j} = d :=
    (Fintype.card_congr (e.trans suffixEquiv.symm)).trans (Fintype.card_fin d)
  let i : EqualGrade tag := ⟨j,hc⟩
  have hs : WholeCut (reloc tag i) σ := by
    intro x
    rw [← reloc_iff tag i]
    simpa [permutedTag, i] using hj (σ x)
  exact (Finset.mem_filter.mp hσ).2 ⟨i,hs⟩

@[expose] noncomputable def matchedMap (tag : Fin (q+d) → J) (j : EqualGrade tag) :
    {x // tag x = j.val} ≃ Fin d :=
  ((reloc tag j).subtypeEquiv (reloc_iff tag j)).trans suffixEquiv.symm

@[expose] noncomputable def freeMap (tag : Fin (q+d) → J) (j : EqualGrade tag) :
    {x // tag x ≠ j.val} ≃ Fin q :=
  ((reloc tag j).subtypeEquiv (fun x => not_congr (reloc_iff tag j x))).trans prefixEquiv.symm

theorem matchedMap_apply (tag : Fin (q+d) → J) (j : EqualGrade tag) (x : {x // tag x = j.val}) :
    finSumFinEquiv (Sum.inr (matchedMap tag j x) : Fin q ⊕ Fin d) = reloc tag j x.val := by
  have h := suffixEquiv.apply_symm_apply (((reloc tag j).subtypeEquiv (reloc_iff tag j)) x)
  exact congrArg Subtype.val h

theorem freeMap_apply (tag : Fin (q+d) → J) (j : EqualGrade tag) (x : {x // tag x ≠ j.val}) :
    finSumFinEquiv (Sum.inl (freeMap tag j x) : Fin q ⊕ Fin d) = reloc tag j x.val := by
  have h := prefixEquiv.apply_symm_apply
    (((reloc tag j).subtypeEquiv (fun x => not_congr (reloc_iff tag j x))) x)
  exact congrArg Subtype.val h

@[expose] noncomputable def matchedFactor {ι : Type*} (tag : Fin (q+d) → J)
    (F : (j : J) → ({x // tag x = j} → ι) → ℝ)
    (j : EqualGrade tag) (w : Fin d → ι) : ℝ :=
  F j.val (w ∘ matchedMap tag j)

@[expose] noncomputable def freeFactor {ι : Type*} (tag : Fin (q+d) → J)
    (F : (j : J) → ({x // tag x = j} → ι) → ℝ)
    (j : EqualGrade tag) (v : Fin q → ι) : ℝ :=
  remainingFactor tag F j.val (v ∘ freeMap tag j)

theorem labeledTensor_reloc {ι : Type*} (tag : Fin (q+d) → J)
    (F : (j : J) → ({x // tag x = j} → ι) → ℝ)
    (j : EqualGrade tag) (z : Fin (q+d) → ι) :
    labeledTensor tag F (z ∘ reloc tag j) =
      appendTensor (freeFactor tag F j) (matchedFactor tag F j) z := by
  rw [labeledTensor_at_block tag F j.val]
  have hfree : (fun k : {x // tag x ≠ j.val} => (z ∘ reloc tag j) k.val) =
      (appendWordEquiv.symm z).1 ∘ (freeMap tag j) := by
    funext k
    change z (reloc tag j k.val) = z (finSumFinEquiv (Sum.inl (freeMap tag j k)))
    rw [freeMap_apply]
  have hmatched : (fun k : {x // tag x = j.val} => (z ∘ reloc tag j) k.val) =
      (appendWordEquiv.symm z).2 ∘ (matchedMap tag j) := by
    funext k
    change z (reloc tag j k.val) = z (finSumFinEquiv (Sum.inr (matchedMap tag j k)))
    rw [matchedMap_apply]
  rw [hfree,hmatched]
  unfold appendTensor freeFactor matchedFactor
  exact mul_comm _ _

#print axioms labeledTensor_reloc
#print axioms unmatched_no_label
#print axioms reloc_disjoint
end Green17.SymmetricChaos
