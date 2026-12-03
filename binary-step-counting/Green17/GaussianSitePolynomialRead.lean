module
public import Green17.GaussianSitePolynomialEnergy
public import Green17.PhysicalFiniteCoefficientSplit

public section
open MeasureTheory Filter
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct

variable {I : Type*} (S : I → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]

/-- The abstract graded L² polynomial reads the actual finite multilinear
coefficient sum on the complement Gaussian scores. -/
theorem siteGaussianPolynomialL2_ae (d : ℕ)
    (c : ∀ i, (S i → Fin 3) → ℝ) (i : I)
    (hc : ∀ w, d < siteModeDegree w → c i w = 0) :
    (siteGaussianPolynomialL2 S d c i : (S i × Fin 2 → ℝ) → ℝ)
      =ᵐ[std (S i × Fin 2)] fun x => ∑ w, c i w * siteGaussianMode w x := by
  classical
  unfold siteGaussianPolynomialL2
  refine (Lp.coeFn_finsetSum Finset.univ _).trans ((eventuallyEq_sum (fun w _ =>
    (Lp.coeFn_smul _ _).trans ((siteGaussianModeArray_ae w.val).fun_comp (fun x => c i w.val * x)))).trans ?_)
  exact Filter.Eventually.of_forall fun x => by
    rw [Finset.sum_apply]
    change (∑ w : {w : S i → Fin 3 // siteModeDegree w ≤ d}, c i w.val * siteGaussianMode w.val x) = _
    have he := Finset.sum_subtype_eq_sum_filter (s := (Finset.univ : Finset (S i → Fin 3)))
      (p := fun w => siteModeDegree w ≤ d) (fun w => c i w * siteGaussianMode w x)
    rw [Finset.subtype_univ] at he
    rw [he]
    exact Finset.sum_subset (Finset.filter_subset _ _) (fun w _ hw => by
      rw [hc _ (Nat.lt_of_not_ge (fun h => hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))),zero_mul])

theorem physicalHeadSlice_degree_tail_le {m n : ℕ} (h : Fin m → Fin 3) (t : Fin n → Fin 3) :
    siteModeDegree t ≤ siteModeDegree (appendWord h t) := by
  apply Fintype.card_le_of_injective (fun u : {i // t i ≠ 0} =>
    (⟨finSumFinEquiv (.inr u.val),by simpa [appendWord] using u.property⟩ :
      {i // appendWord h t i ≠ 0}))
  intro u v huv
  exact Subtype.ext (Sum.inr.inj (finSumFinEquiv.injective (congrArg Subtype.val huv)))

theorem physicalHeadSlice_single_energy_le {m n : ℕ}
    (c : (Fin (m+n) → Fin 3) → ℝ) (h : Fin m → Fin 3) :
    (∑ t, (physicalHeadSlice c h t)^2) ≤ ∑ w, (c w)^2 := by
  rw [← physicalHeadSlice_energy c]
  exact Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun t _ => sq_nonneg _) (Finset.mem_univ h)

#print axioms siteGaussianPolynomialL2_ae
#print axioms physicalHeadSlice_degree_tail_le
#print axioms physicalHeadSlice_single_energy_le
end Green17.PhaseHaar
