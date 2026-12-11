module
public import Green17.PhaseHybridBlockSplit
public import Green17.JointHybridThirdSum
public import Green17.JointSiteProductReplacement

public section
open MeasureTheory
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17

variable {n : ℕ}

abbrev JointHybridRest (b : Fin (n+1) → Bool) (i : Fin (n+1)) :=
  ∀ t : Fin n, JointHybridBlock (b (i.succAbove t))

@[expose] noncomputable def jointHybridRestLaw (b : Fin (n+1) → Bool) (i : Fin (n+1)) :
    Measure (JointHybridRest b i) :=
  Measure.pi (fun t => jointHybridBlockMeasure (b (i.succAbove t)))

instance jointHybridRestLawProbability (b : Fin (n+1) → Bool) (i : Fin (n+1)) :
    IsProbabilityMeasure (jointHybridRestLaw b i) :=
  inferInstanceAs (IsProbabilityMeasure
    (Measure.pi (fun t => jointHybridBlockMeasure (b (i.succAbove t)))))

@[expose] def jointHybridSeparateSite (b : Fin (n+1) → Bool) (i : Fin (n+1)) :
    ((t : Fin (n+1)) → JointHybridBlock (b t)) ≃ᵐ
      JointHybridRest b i × JointHybridBlock (b i) :=
  (MeasurableEquiv.piFinSuccAbove (fun t => JointHybridBlock (b t)) i).trans
    MeasurableEquiv.prodComm

@[simp] theorem jointHybridSeparateSite_apply (b : Fin (n+1) → Bool) (i : Fin (n+1))
    (x : (t : Fin (n+1)) → JointHybridBlock (b t)) :
    jointHybridSeparateSite b i x = ((fun t => x (i.succAbove t)), x i) := rfl

theorem jointHybridSeparateSite_measurePreserving (b : Fin (n+1) → Bool) (i : Fin (n+1)) :
    MeasurePreserving (jointHybridSeparateSite b i)
      (jointHybridLaw b) ((jointHybridRestLaw b i).prod (jointHybridBlockMeasure (b i))) := by
  exact Measure.measurePreserving_swap.comp
    (measurePreserving_piFinSuccAbove (fun t => jointHybridBlockMeasure (b t)) i)

set_option maxHeartbeats 1000000 in
theorem jointHybrid_site_linear_integrable (b : Fin (n+1) → Bool)
    (c : Fin 3 → (Fin (n+1) → Fin 3) → ℝ) (i : Fin (n+1)) :
    Integrable (fun zx : JointHybridRest b i × JointHybridBlock (b i) =>
      |jointSiteLinear (b i) (fun e => siteSliceCoefficient b e.1 (c e.1) i e.2.succ zx.1) zx.2|^3)
      ((jointHybridRestLaw b i).prod (jointHybridBlockMeasure (b i))) := by
  let e := jointHybridSeparateSite b i
  let g := fun zx : JointHybridRest b i × JointHybridBlock (b i) =>
    |jointSiteLinear (b i) (fun k => siteSliceCoefficient b k.1 (c k.1) i k.2.succ zx.1) zx.2|^3
  have hv := jointHybrid_active_sum_third_integrable b c i
  have hcomp : Integrable (g ∘ e) (jointHybridLaw b) := by
    apply hv.congr
    filter_upwards with x
    change |∑ j, jointHybridPolynomial b j (activeModeCoeffs (c j) i) x|^3 =
      |jointSiteLinear (b i)
        (fun k => siteSliceCoefficient b k.1 (c k.1) i k.2.succ (fun t => x (i.succAbove t)))
        (x i)|^3
    rw [jointHybrid_active_sum_is_site_linear]
  exact ((jointHybridSeparateSite_measurePreserving b i).integrable_comp_emb
    e.measurableEmbedding).1 hcomp

@[expose] noncomputable def jointHybridTestPhase (b : Fin (n+1) → Bool)
    (c : Fin 3 → (Fin (n+1) → Fin 3) → ℝ) (x : ∀ t, JointHybridBlock (b t)) : ℂ :=
  smoothPhase 1 (∑ j, jointHybridPolynomial b j (c j) x)

@[expose] noncomputable def jointHybridSitePhase (b : Fin (n+1) → Bool)
    (c : Fin 3 → (Fin (n+1) → Fin 3) → ℝ) (i : Fin (n+1))
    (zx : JointHybridRest b i × JointHybridBlock (b i)) : ℂ :=
  smoothPhase 1 ((∑ j, siteSliceCoefficient b j (c j) i 0 zx.1) +
    jointSiteLinear (b i) (fun e => siteSliceCoefficient b e.1 (c e.1) i e.2.succ zx.1) zx.2)

theorem jointHybridTestPhase_eq_site (b : Fin (n+1) → Bool)
    (c : Fin 3 → (Fin (n+1) → Fin 3) → ℝ) (i : Fin (n+1))
    (x : ∀ t, JointHybridBlock (b t)) :
    jointHybridTestPhase b c x = jointHybridSitePhase b c i (jointHybridSeparateSite b i x) := by
  rw [jointHybridTestPhase, jointHybridSitePhase, jointHybridSeparateSite_apply,
    jointHybrid_sum_split_site]

theorem jointHybridTestPhase_integrable (b : Fin (n+1) → Bool)
    (c : Fin 3 → (Fin (n+1) → Fin 3) → ℝ) :
    Integrable (jointHybridTestPhase b c) (jointHybridLaw b) := by
  have hi (j : Fin 3) : Integrable (jointHybridPolynomial b j (c j)) (jointHybridLaw b) := by
    simpa only [pow_one] using jointHybridPolynomial_integrable_pow b j (c j) 1
  have hsum : Integrable (fun x => ∑ j, jointHybridPolynomial b j (c j) x) (jointHybridLaw b) :=
    integrable_finsetSum _ (fun j _ => hi j)
  have hcont : Continuous (smoothPhase 1) := by unfold smoothPhase; fun_prop
  exact Integrable.of_bound (hcont.comp_aestronglyMeasurable hsum.aestronglyMeasurable) 1
    (Filter.Eventually.of_forall fun x => (smoothPhase_norm _ _).le)

theorem jointHybridSitePhase_integrable (b : Fin (n+1) → Bool)
    (c : Fin 3 → (Fin (n+1) → Fin 3) → ℝ) (i : Fin (n+1)) :
    Integrable (jointHybridSitePhase b c i)
      ((jointHybridRestLaw b i).prod (jointHybridBlockMeasure (b i))) := by
  let e := jointHybridSeparateSite b i
  apply ((jointHybridSeparateSite_measurePreserving b i).integrable_comp_emb
    e.measurableEmbedding).1
  exact (jointHybridTestPhase_integrable b c).congr
    (Filter.Eventually.of_forall fun x => jointHybridTestPhase_eq_site b c i x)

theorem jointHybridTestPhase_integral_eq_site (b : Fin (n+1) → Bool)
    (c : Fin 3 → (Fin (n+1) → Fin 3) → ℝ) (i : Fin (n+1)) :
    (∫ x, jointHybridTestPhase b c x ∂jointHybridLaw b) =
      ∫ zx, jointHybridSitePhase b c i zx ∂(jointHybridRestLaw b i).prod
        (jointHybridBlockMeasure (b i)) := by
  calc
    _ = ∫ x, jointHybridSitePhase b c i (jointHybridSeparateSite b i x) ∂jointHybridLaw b :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => jointHybridTestPhase_eq_site b c i x)
    _ = _ := (jointHybridSeparateSite_measurePreserving b i).integral_comp'
      (jointHybridSitePhase b c i)

theorem jointHybrid_active_third_integral_eq_site (b : Fin (n+1) → Bool)
    (c : Fin 3 → (Fin (n+1) → Fin 3) → ℝ) (i : Fin (n+1)) :
    (∫ x, |∑ j, jointHybridPolynomial b j (activeModeCoeffs (c j) i) x|^3 ∂jointHybridLaw b) =
      ∫ zx : JointHybridRest b i × JointHybridBlock (b i),
        |jointSiteLinear (b i) (fun e => siteSliceCoefficient b e.1 (c e.1) i e.2.succ zx.1) zx.2|^3
        ∂(jointHybridRestLaw b i).prod (jointHybridBlockMeasure (b i)) := by
  let g := fun zx : JointHybridRest b i × JointHybridBlock (b i) =>
    |jointSiteLinear (b i) (fun e => siteSliceCoefficient b e.1 (c e.1) i e.2.succ zx.1) zx.2|^3
  calc
    _ = ∫ x, g (jointHybridSeparateSite b i x) ∂jointHybridLaw b := by
      apply integral_congr_ae
      filter_upwards with x
      rw [jointHybrid_active_sum_is_site_linear]
      rfl
    _ = _ := (jointHybridSeparateSite_measurePreserving b i).integral_comp' g

#print axioms jointHybridTestPhase_integral_eq_site
#print axioms jointHybrid_site_linear_integrable
end Green17.PhaseHaar
