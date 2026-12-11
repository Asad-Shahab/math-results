module
public import Green17.FiniteHeadGram
public import Green17.RoleHybridFourthMoment

public section
open MeasureTheory
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17

theorem roleHybridScore_gram (b : Bool) (k l : Fin 3) :
    (∫ x, roleHybridSiteMode b k x * roleHybridSiteMode b l x ∂roleHybridSiteMeasure b) =
      if k = l then 1 else 0 := by
  let w : Fin 2 → Fin 3 := Fin.cons k (fun _ => l)
  have H := roleHybridSiteMode_moment (by decide : 2 ≤ 4) b w
  simp only [Fin.prod_univ_two,w,Fin.cons_zero,Fin.cons_succ] at H
  exact H.trans (hybridMode_orthogonal b k l)

variable {n : ℕ} (b : Fin n → Bool)

@[expose] noncomputable def physicalHeadScore (k : Fin n → Fin 3)
    (x : (i : Fin n) → RoleHybridSite (b i)) : ℝ :=
  ∏ i, roleHybridSiteMode (b i) (k i) (x i)

theorem physicalHeadScore_gram (k l : Fin n → Fin 3) :
    (∫ x, physicalHeadScore b k x * physicalHeadScore b l x
      ∂Measure.pi (fun i => roleHybridSiteMeasure (b i))) = if k=l then 1 else 0 := by
  classical
  unfold physicalHeadScore
  simp_rw [← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod (fun i x => roleHybridSiteMode (b i) (k i) x * roleHybridSiteMode (b i) (l i) x)]
  simp_rw [roleHybridScore_gram]
  by_cases he : k=l
  · simp [he]
  · have hi : ∃ i, k i ≠ l i := by
      by_contra! hh
      exact he (funext hh)
    obtain ⟨i,hi⟩ := hi
    rw [if_neg he]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem physicalHeadScore_memLp (k : Fin n → Fin 3) :
    MemLp (physicalHeadScore b k) 2 (Measure.pi fun i => roleHybridSiteMeasure (b i)) := by
  have H (a : Bool) (j : Fin 3) : Measurable (roleHybridSiteMode a j) := by
    cases a
    · exact measurable_of_finite _
    · change Measurable (gaussianPairMode j)
      unfold gaussianPairMode
      split_ifs <;> fun_prop
  have he : Measurable (physicalHeadScore b k) := by
    exact Finset.measurable_prod _ fun i _ => (H (b i) (k i)).comp (measurable_pi_apply i)
  refine (memLp_two_iff_integrable_sq he.aestronglyMeasurable).2 (.of_integral_ne_zero ?_)
  simp_rw [pow_two,physicalHeadScore_gram b k k]
  simp

theorem physicalHeadScore_replacement {T : Type*} [MeasurableSpace T] (ν : Measure T) [SFinite ν]
    (b' : Fin n → Bool) (c : (Fin n → Fin 3) → T → ℝ) (hc : ∀ i, MemLp (c i) 2 ν) :
    (∫ q, (∑ i, physicalHeadScore b i q.1 * c i q.2)^2
      ∂((Measure.pi (fun i => roleHybridSiteMeasure (b i))).prod ν)) =
    ∫ q, (∑ i, physicalHeadScore b' i q.1 * c i q.2)^2
      ∂((Measure.pi (fun i => roleHybridSiteMeasure (b' i))).prod ν) :=
  finiteHead_integral_sq_replace _ ν _ _ _ c (physicalHeadScore_memLp b) (physicalHeadScore_memLp b')
    hc (physicalHeadScore_gram b) (physicalHeadScore_gram b')

#print axioms physicalHeadScore_replacement
end Green17.PhaseHaar
