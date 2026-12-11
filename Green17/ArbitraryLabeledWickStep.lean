module
public import Green17.LiteralLayoutRelocation

public section
open Filter
open scoped BigOperators Topology Matrix.Norms.L2Operator
namespace Green17.SymmetricChaos

/-- Wick multiplication with literally labeled slots. Every non-whole overlap
vanishes under the corresponding operator-norm smallness hypotheses. -/
theorem tendsto_primitive_mul_literal_labeled {S J : Type*} [Fintype J] [DecidableEq J]
    {l : Filter S} {ι : S → Type*} [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)]
    {q d : ℕ} (hd : 0 < d)
    (tag : Fin (q+d) → J)
    (F : (s : S) → (j : J) → ({x // tag x = j} → ι s) → ℝ)
    {A : (s : S) → (Fin d → ι s) → ℝ} (hA : ∀ s, Symmetric (A s))
    {CA : ℝ} (hCA : 0 ≤ CA) (CF : J → ℝ) (hCF : ∀ j, 0 ≤ CF j)
    (ha : ∀ᶠ s in l, wordNorm (A s) ≤ CA)
    (hf : ∀ᶠ s in l, ∀ j, arrayNorm (F s j) ≤ CF j)
    (hopProper : ∀ r : Fin (min d (q+d)+1), 0 < r.val → r.val < d →
      Tendsto (fun s => ‖flatten (transportArray (leftSize r) (A s))‖) l (𝓝 0))
    (hopOld : ∀ (σ : Equiv.Perm (Fin (q+d))) j,
      (∃ i : Fin q, prefixPred (fun x => permutedTag tag σ x = j) i) →
      (∃ i : Fin d, suffixPred (fun x => permutedTag tag σ x = j) i) →
      Tendsto (fun s => ‖leftBlockMatrix (fun x => permutedTag tag σ x = j)
        (permutedFactors (F s) σ j)‖) l (𝓝 0))
    (hopNew : ∀ (σ : Equiv.Perm (Fin (q+d))) j,
      (∃ i : Fin d, suffixPred (fun x => permutedTag tag σ x = j) i) →
      (∃ i : Fin d, ¬suffixPred (fun x => permutedTag tag σ x = j) i) →
      Tendsto (fun s => ‖middleBlockMatrix (fun x => permutedTag tag σ x = j)
        (A s)‖) l (𝓝 0)) :
    Tendsto (fun s => ‖(∑ r, productTermL2 (A s) (symmetrize (labeledTensor tag (F s))) r) -
      (chaosL2 (appendTensor (A s) (labeledTensor tag (F s))) +
        wholeContributionL2 (A s) (freeFactor tag (F s)) (matchedFactor tag (F s)))‖)
      l (𝓝 0) := by
  let T := fun s => labeledTensor tag (F s)
  have ht : ∀ᶠ s in l, wordNorm (T s) ≤ ∏ j, CF j := by
    filter_upwards [hf] with s hs
    change arrayNorm (labeledTensor tag (F s)) ≤ _
    rw [arrayNorm_labeledTensor]
    exact Finset.prod_le_prod₀ (fun j _ => Real.sqrt_nonneg _) (fun j _ => hs j)
  apply tendsto_primitive_mul_labeled_top_of_unmatched hd hA ha ht (reloc tag)
    (fun s => freeFactor tag (F s)) (fun s => matchedFactor tag (F s))
    (fun h σ => reloc_disjoint hd tag h σ) (fun s j v => labeledTensor_reloc tag (F s) j v)
    hopProper
  intro σ hσ
  refine tendsto_fullFixed_labeled_unmatched hd σ (permutedTag tag σ)
    (fun s => permutedFactors (F s) σ) (fun s z => labeledTensor_permute tag (F s) σ z)
    (unmatched_no_label tag σ hσ) hCA CF hCF ha ?_ (hopOld σ) (hopNew σ)
  filter_upwards [hf] with s hs j
  change arrayNorm (fun u => F s j (u ∘ permutedFiber tag σ j)) ≤ CF j
  rw [arrayNorm_relabel (permutedFiber tag σ j)]
  exact hs j

#print axioms tendsto_primitive_mul_literal_labeled
end Green17.SymmetricChaos
