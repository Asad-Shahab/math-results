module
public import Green17.CanonicalWickTensor
public import Green17.PrimitiveWickShorter

public section
open scoped BigOperators
namespace Green17.SymmetricChaos

variable {J ι : Type*} [Fintype J] [DecidableEq J] {q : ℕ}

theorem all_linear_unmatched_empty (tag : Fin (q+1) → J)
    (hcard : ∀ j, Fintype.card {x // tag x = j} = 1) :
    unmatchedPerms (reloc tag) = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro σ hσ
  let t := finSumFinEquiv (Sum.inr (0 : Fin 1) : Fin q ⊕ Fin 1)
  let u := σ.symm t
  let j : EqualGrade tag := ⟨tag u, hcard (tag u)⟩
  have hu : suffixSlot (q := q) (r := 1) (σ u) := by
    change suffixSlot (σ (σ.symm t))
    rw [Equiv.apply_symm_apply]
    exact suffixSlot_inr _
  have hj : WholeCut (reloc tag j) σ := by
    intro x
    rw [← reloc_iff tag j x]
    constructor
    · intro h
      haveI : Subsingleton {y // tag y = j.val} :=
        Fintype.card_le_one_iff_subsingleton.mp (by rw [hcard j.val])
      have he : (⟨x,h⟩ : {y // tag y = j.val}) = ⟨u,rfl⟩ := Subsingleton.elim _ _
      have hxu : x = u := congrArg Subtype.val he
      subst x
      exact hu
    · intro h
      haveI : Subsingleton {y : Fin (q+1) // suffixSlot (q := q) (r := 1) y} :=
        Fintype.card_le_one_iff_subsingleton.mp (by
          have he := Fintype.card_congr (suffixEquiv (q := q) (r := 1))
          rw [Fintype.card_fin] at he
          omega)
      have he : (⟨σ x,h⟩ : {y : Fin (q+1) // suffixSlot y}) = ⟨σ u,hu⟩ :=
        Subsingleton.elim _ _
      have hxu := σ.injective (congrArg Subtype.val he)
      rw [hxu]
  exact (Finset.mem_filter.mp hσ).2 ⟨j,hj⟩

theorem symmetric_degree_one (A : (Fin 1 → ι) → ℝ) : Symmetric A := by
  intro u σ
  apply congrArg A
  funext i
  exact congrArg u (Subsingleton.elim _ _)

/-- Degree-one Gaussian blocks obey exactly the same whole-block rule.
This provides a checked reference recurrence for common Gaussian moments. -/
theorem linear_wick_step_exact [Fintype ι] [DecidableEq ι]
    (tag : Fin (q+1) → J) (hcard : ∀ j, Fintype.card {x // tag x = j} = 1)
    (A : (Fin 1 → ι) → ℝ) (F : ∀ j, ({x // tag x = j} → ι) → ℝ) :
    (∑ r : Fin (min 1 (q+1)+1), productTermL2 A (symmetrize (labeledTensor tag F)) r) =
      chaosL2 (appendTensor A (labeledTensor tag F)) +
        wholeContributionL2 A (freeFactor tag F) (matchedFactor tag F) := by
  classical
  have huniv : (Finset.univ : Finset (Fin (min 1 (q+1)+1))) = {0, fullLeftOrder q 1} := by
    ext r
    simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton]
    have h : r.val ≤ 1 := (Nat.lt_succ_iff.mp r.isLt).trans (min_le_left _ _)
    rcases (show r.val = 0 ∨ r.val = 1 by omega) with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  have h0 : (0 : Fin (min 1 (q+1)+1)) ∉ ({fullLeftOrder q 1} : Finset _) := by
    intro h
    have hh := congrArg Fin.val (Finset.mem_singleton.mp h)
    simp [fullLeftOrder] at hh
  have h := productTerm_fullLeft_decompose (symmetric_degree_one A) (labeledTensor tag F)
    (reloc tag) (freeFactor tag F) (matchedFactor tag F) (fun h σ => reloc_disjoint (by decide) tag h σ)
    (fun j z => labeledTensor_reloc tag F j z)
  have hz : unmatchedContributionL2 A (labeledTensor tag F) (reloc tag) = 0 := by
    simp [unmatchedContributionL2, all_linear_unmatched_empty tag hcard]
  rw [hz, zero_add] at h
  conv_lhs => rw [huniv, Finset.sum_insert h0, Finset.sum_singleton, productTerm_zero]
  rw [h, chaosL2_appendTensor_symmetrize_right]

#print axioms linear_wick_step_exact
end Green17.SymmetricChaos
