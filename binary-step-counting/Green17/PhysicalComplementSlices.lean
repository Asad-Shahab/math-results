module
public import Green17.GaussianSitePolynomialRead
public import Green17.GlobalComplementLimits

public section
open MeasureTheory Filter
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct

variable (N : ℕ → ℕ)

@[expose] def physicalSplice {m i : ℕ} (h : Fin m → Fin 3)
    (t : physicalTailSites N m i → Fin 3) (s : Fin (N i)) : Fin 3 :=
  if hs : s.val < m then h ⟨s.val,hs⟩ else t ⟨s,Nat.le_of_not_gt hs⟩

theorem physicalSplice_tail {m i : ℕ} (h : Fin m → Fin 3)
    (t : physicalTailSites N m i → Fin 3) (s : physicalTailSites N m i) :
    physicalSplice N h t s.val = t s := by
  rw [physicalSplice,dite_eq_right (Nat.not_lt_of_ge s.property)]

theorem physicalSplice_injective {m i : ℕ} (h : Fin m → Fin 3) :
    Function.Injective (physicalSplice N (i := i) h) := by
  intro t u he
  funext s
  have H := congrFun he s.val
  rwa [physicalSplice_tail,physicalSplice_tail] at H

theorem physicalSplice_tail_degree_le {m i : ℕ} (h : Fin m → Fin 3)
    (t : physicalTailSites N m i → Fin 3) :
    siteModeDegree t ≤ siteModeDegree (physicalSplice N h t) := by
  apply Fintype.card_le_of_injective (fun u : {s // t s ≠ 0} =>
    (⟨u.val.val,by simpa only [physicalSplice_tail] using u.property⟩ :
      {s // physicalSplice N h t s ≠ 0}))
  intro u v huv
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun x : {s : Fin (N i) // physicalSplice N h t s ≠ 0} => x.val) huv

@[expose] def physicalComplementSlice
    (c : ∀ i, (Fin (N i) → Fin 3) → ℝ) {m : ℕ} (h : Fin m → Fin 3) (i : ℕ)
    (t : physicalTailSites N m i → Fin 3) : ℝ :=
  c i (physicalSplice N h t)

theorem physicalComplementSlice_energy
    (c : ∀ i, (Fin (N i) → Fin 3) → ℝ) {m : ℕ} (h : Fin m → Fin 3) (i : ℕ) :
    (∑ t, (physicalComplementSlice N c h i t)^2) ≤ ∑ w, (c i w)^2 := by
  classical
  let e : (physicalTailSites N m i → Fin 3) ↪ (Fin (N i) → Fin 3) :=
    ⟨_,physicalSplice_injective N (i := i) h⟩
  change (∑ t, (c i (e t))^2) ≤ _
  have he := Finset.sum_map Finset.univ e (fun w => (c i w)^2)
  rw [← he]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

#print axioms physicalSplice_tail_degree_le
#print axioms physicalComplementSlice_energy
end Green17.PhaseHaar
