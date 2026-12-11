module
public import Green17.ProductMixture

/-! Projection to the two independently uniform outer symbols. -/
public section
open scoped BigOperators
namespace Green17

abbrev OuterPair := Sym3 × Sym3
abbrev RetainedAtom := Sym3 × (Triple Sym3 × Triple Sym3)

/-- Repack an atom so the two outer labels are one factor. -/
def outerAtomEquiv : SymmetricPathAtom ≃ OuterPair × RetainedAtom where
  toFun := fun s => ((s.1,s.2.2.1),(s.2.1,s.2.2.2))
  invFun := fun s => (s.1.1,s.2.1,s.1.2,s.2.2)

@[expose] def outerWordPair {I : Type*} (x : I → SymmetricPathAtom) : (I → Sym3) × (I → Sym3) :=
  (fun i => (x i).1, fun i => (x i).2.2.1)

theorem outer_pair_marginal (a b : Sym3) :
    (∑ r : RetainedAtom, symmetricAtomMass (outerAtomEquiv.symm ((a,b),r))) = (1 : ℝ)/9 := by
  rw [Fintype.sum_prod_type]
  exact symmetricPathMass_sum_middle a b

/-- The joint outer words in the symmetric experiment are independent uniform
words, despite the dependence of the middle label on them. -/
theorem outer_pair_word_marginal {I : Type*} [Fintype I] [DecidableEq I]
    (f : ((I → Sym3) × (I → Sym3)) → ℝ) :
    (∑ x : I → SymmetricPathAtom, (∏ i, symmetricAtomMass (x i)) * f (outerWordPair x)) =
      ∑ p : (I → Sym3) × (I → Sym3), ((1 : ℝ)/9)^(Fintype.card I) * f p := by
  classical
  let e : (I → SymmetricPathAtom) ≃ (I → OuterPair) × (I → RetainedAtom) :=
    (Equiv.piCongrRight fun _ : I => outerAtomEquiv).trans
      (Equiv.arrowProdEquivProdArrow I (fun _ => OuterPair) (fun _ => RetainedAtom))
  have first :
      (∑ x : I → SymmetricPathAtom, (∏ i, symmetricAtomMass (x i)) * f (outerWordPair x)) =
        ∑ z : (I → OuterPair) × (I → RetainedAtom),
          (∏ i, symmetricAtomMass (outerAtomEquiv.symm (z.1 i,z.2 i))) *
            f (fun i => (z.1 i).1, fun i => (z.1 i).2) := by
    apply Fintype.sum_equiv e
    intro x
    rfl
  rw [first, Fintype.sum_prod_type]
  let e' := Equiv.arrowProdEquivProdArrow I (fun _ => Sym3) (fun _ => Sym3)
  apply Fintype.sum_equiv e'
  intro x
  change (∑ y : I → RetainedAtom, (∏ i, symmetricAtomMass (outerAtomEquiv.symm (x i,y i))) * f (e' x)) = _
  rw [← Finset.sum_mul]
  congr 1
  rw [← Fintype.prod_sum (fun i r => symmetricAtomMass (outerAtomEquiv.symm (x i,r)))]
  simp_rw [show ∀ z : OuterPair,
    (∑ r : RetainedAtom, symmetricAtomMass (outerAtomEquiv.symm (z,r))) = (1 : ℝ)/9
    from fun z => outer_pair_marginal z.1 z.2]
  simp

/-- Swapping the outer labels commutes with forgetting all retained labels. -/
theorem outerWordPair_swap {I : Type*} [DecidableEq I] (S : Finset I)
    (x : I → SymmetricPathAtom) :
    outerWordPair (swapSymmetricWord S x) = exchangePair S (outerWordPair x) := by
  apply Prod.ext <;> funext i <;> by_cases hi : i ∈ S <;>
    simp [outerWordPair, swapSymmetricWord, symAtomSwap, exchangePair, exchange, hi]

theorem swapSymmetricAverage_outer {I : Type*} [Fintype I] [DecidableEq I]
    (f : ((I → Sym3) × (I → Sym3)) → ℂ) (x : I → SymmetricPathAtom) :
    swapSymmetricAverage (fun y => f (outerWordPair y)) x =
      swapAverage f (outerWordPair x) := by
  unfold swapSymmetricAverage swapAverage
  simp [outerWordPair_swap]

/-- Reduction of the symmetric part of BKLM's restricted correlation to the
actual swap squared norm on independently uniform outer words. -/
theorem symmetric_restricted_swap_square_le {I : Type*} [Fintype I] [DecidableEq I]
    (f : ((I → Sym3) × (I → Sym3)) → ℂ) (g : (I → SymmetricPathAtom) → ℂ)
    (hg : ∀ S x, g (swapSymmetricWord S x) = g x) (hg1 : ∀ x, ‖g x‖ ≤ 1) :
    ‖∑ x : I → SymmetricPathAtom,
      (∏ i, (symmetricAtomMass (x i) : ℂ)) * (f (outerWordPair x) * g x)‖^2 ≤
      ∑ p : (I → Sym3) × (I → Sym3),
        ((1 : ℝ)/9)^(Fintype.card I) * ‖swapAverage f p‖^2 := by
  have h := symmetric_product_swap_correlation_square_le (fun x => f (outerWordPair x)) g hg hg1
  simp_rw [swapSymmetricAverage_outer] at h
  rw [outer_pair_word_marginal (fun p => ‖swapAverage f p‖^2)] at h
  exact h

end Green17
