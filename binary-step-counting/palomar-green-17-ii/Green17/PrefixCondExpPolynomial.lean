module
public import Green17.ProductReadConditional
public import Green17.InfiniteRawProductSplit

public section
open MeasureTheory Filter
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17.PrefixHitting

variable {Ω R B T K : Type*} [MeasurableSpace Ω] [MeasurableSpace R]
  [MeasurableSpace B] [MeasurableSpace T] [Fintype K]
variable (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (γ : Measure R) [IsProbabilityMeasure γ] (α : Measure B) [IsProbabilityMeasure α]
variable (β : Measure T) [IsProbabilityMeasure β]
variable (read : Ω → (R × B) × T)
variable (hr : MeasurePreserving read μ ((γ.prod α).prod β))

include hr in
/-- Averaging out independent later sites changes just the residual
coefficients of a finite prefix polynomial. -/
theorem condExp_read_prefix_polynomial
    (s : K → B → ℝ) (c : K → R × T → ℝ)
    (hs : ∀ k, Measurable (s k)) (hc : ∀ k, Measurable (c k))
    (hCi : ∀ k, Integrable (c k) (γ.prod β))
    (hFi : Integrable (fun z : (R × B) × T => ∑ k, s k z.1.2 * c k (z.1.1,z.2))
      ((γ.prod α).prod β)) :
    μ[(fun ω => ∑ k, s k (read ω).1.2 * c k ((read ω).1.1,(read ω).2)) |
      headReadSpace read] =ᵐ[μ] fun ω =>
      ∑ k, s k (read ω).1.2 * ∫ y, c k ((read ω).1.1,y) ∂β := by
  let f (z : (R × B) × T) := ∑ k, s k z.1.2 * c k (z.1.1,z.2)
  have hf : StronglyMeasurable f := (Finset.measurable_sum _ (fun k _ =>
      ((hs k).comp (measurable_snd.comp measurable_fst)).mul
       ((hc k).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))).stronglyMeasurable
  have H := condExp_productRead μ (γ.prod α) β read hr f hf hFi
  apply H.trans
  have hr₀ : MeasurePreserving (fun ω => (read ω).1.1) μ γ :=
    (measurePreserving_fst (μ := γ) (ν := α)).comp
      ((measurePreserving_fst (μ := γ.prod α) (ν := β)).comp hr)
  have hS : ∀ᵐ r ∂γ, ∀ k : K, Integrable (fun y => c k (r,y)) β :=
    ae_all_iff.2 (fun k => (hCi k).prod_right_ae)
  have hSc := (hr₀.quasiMeasurePreserving.ae hS)
  filter_upwards [hSc] with ω hω
  unfold f
  change (∫ y, ∑ k, s k (read ω).1.2 * c k ((read ω).1.1,y) ∂β) = _
  rw [integral_finsetSum _ (fun k _ => (hω k).const_mul _)]
  simp_rw [integral_const_mul]

#print axioms condExp_read_prefix_polynomial
end Green17.PhaseHaar
