module
public import Green17.GaussianSitePolynomial
public import Mathlib.Analysis.InnerProductSpace.Orthonormal

public section
open MeasureTheory Filter
open scoped BigOperators RealInnerProductSpace
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct

variable {S : Type*} [Fintype S] [DecidableEq S]

@[expose] def siteModeMultiIndex (w : S → Fin 3) (a : S × Fin 2) : ℕ :=
  if w a.1 = a.2.succ then 1 else 0

theorem siteModeMultiIndex_injective : Function.Injective (siteModeMultiIndex (S := S)) := by
  intro w v h
  funext s
  have ha (a b : Fin 3) (h : ∀ k : Fin 2, (if a=k.succ then 1 else 0 : ℕ) =
      (if b=k.succ then 1 else 0)) : a=b := by
    fin_cases a <;> fin_cases b <;> first | rfl | exfalso; first | simpa using h 0 | simpa using h 1
  apply ha
  intro k
  exact congrFun h (s,k)

theorem siteGaussianMode_eq_raw (w : S → Fin 3) : siteGaussianMode w = raw (siteModeMultiIndex w) := by
  funext x
  unfold siteGaussianMode raw
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro s _
  rw [Fin.prod_univ_two]
  generalize h : w s = a
  fin_cases a <;>
    norm_num [siteModeMultiIndex,h,siteModeComponent, HermiteGaussian.H,
      Polynomial.hermite_zero,Polynomial.hermite_one]

theorem siteModeMultiIndex_factorial (w : S → Fin 3) :
    factorialWeight (siteModeMultiIndex w) = 1 := by
  unfold factorialWeight
  apply Finset.prod_eq_one
  intro j _
  unfold siteModeMultiIndex
  split_ifs <;> norm_num

theorem siteGaussianMode_gram (w v : S → Fin 3) :
    (∫ x, siteGaussianMode w x * siteGaussianMode v x ∂std (S × Fin 2)) =
      if w=v then 1 else 0 := by
  rw [siteGaussianMode_eq_raw,siteGaussianMode_eq_raw,integral_raw_mul,siteModeMultiIndex_factorial]
  simp only [siteModeMultiIndex_injective.eq_iff]

theorem siteGaussianModeOrthonormal :
    Orthonormal ℝ (fun w : S → Fin 3 => chaosL2 (siteGaussianModeArray w)) := by
  apply orthonormal_iff_ite.mpr
  intro w v
  rw [MeasureTheory.L2.inner_def]
  refine Eq.trans (integral_congr_ae ?_) (siteGaussianMode_gram w v)
  filter_upwards [siteGaussianModeArray_ae w,siteGaussianModeArray_ae v] with x hw hv
  rw [hw,hv]
  simp [Real.inner_apply,mul_comm]

/-- The true changing-dimension Gaussian coefficient slice has its exact
coefficient energy, so the assumed norm bounds can be read off before any limit. -/
theorem siteGaussianPolynomial_energy {I : Type*} (S' : I → Type*) [∀ i, Fintype (S' i)]
    [∀ i, DecidableEq (S' i)] (d : ℕ) (c : ∀ i, (S' i → Fin 3) → ℝ) (i : I) :
    ‖siteGaussianPolynomialL2 S' d c i‖^2 =
      ∑ w : {w : S' i → Fin 3 // siteModeDegree w ≤ d}, (c i w.val)^2 := by
  rw [← real_inner_self_eq_norm_sq]
  unfold siteGaussianPolynomialL2
  let E := {w : S' i → Fin 3 // siteModeDegree w ≤ d}
  have ho : Orthonormal ℝ (fun w : E => chaosL2 (siteGaussianModeArray w.val)) :=
    (siteGaussianModeOrthonormal (S := S' i)).comp Subtype.val Subtype.val_injective
  rw [ho.inner_sum]
  simp [starRingEnd_apply,pow_two]
  rfl

#print axioms siteGaussianPolynomial_energy
end Green17.PhaseHaar
