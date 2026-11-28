module
public import Green17.InfinitePrefixIsometry
public import Green17.InterleaveProductMeasure

public section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace Green17.PhaseHaar
open Green17.PrefixHitting Green17.SymmetricChaos

variable {R : Type*} [MeasurableSpace R] (γ : Measure R) [IsProbabilityMeasure γ]

abbrev GaussianRawTail (m : ℕ) := RawLater (ℝ × ℝ) m

@[expose] noncomputable def hybridRawMeasure (b : Bool) (m : ℕ) :
    Measure ((Fin m → RoleHybridSite b) × (R × GaussianRawTail m)) :=
  (Measure.pi fun _ : Fin m => roleHybridSiteMeasure b).prod (γ.prod (rawLaterLaw gaussianPairMeasure m))

instance (b : Bool) (m : ℕ) : IsProbabilityMeasure (hybridRawMeasure γ b m) := by
  unfold hybridRawMeasure
  infer_instance

@[expose] noncomputable def hybridRawRead (m : ℕ) (x : RoleRawSpace R true) :
    (Fin m → RoleHybridSite true) × (R × GaussianRawTail m) :=
  (rawPrefix m x.2,(x.1,rawTail m x.2))

theorem hybridRawRead_preserving (m : ℕ) :
    MeasurePreserving (hybridRawRead (R := R) m) (roleRawProd γ true) (hybridRawMeasure γ true m) := by
  let α := Measure.pi (fun _ : Fin m => gaussianPairMeasure)
  let β := rawLaterLaw gaussianPairMeasure m
  let h := rawResidSplit_preserving gaussianPairMeasure γ m
  let sw := (Measure.measurePreserving_swap (μ := γ) (ν := α)).prod (MeasurePreserving.id β)
  exact (measurePreserving_prodAssoc α γ β).comp (sw.comp h)

@[expose] noncomputable def hybridRawPolynomial (b : Bool) (m : ℕ)
    (c : (Fin m → Fin 3) → (R × GaussianRawTail m) → ℝ)
    (x : (Fin m → RoleHybridSite b) × (R × GaussianRawTail m)) : ℝ :=
  ∑ k, physicalHeadScore (fun _ : Fin m => b) k x.1 * c k x.2

theorem hybridRawPolynomial_memLp (b : Bool) (m : ℕ)
    (c : (Fin m → Fin 3) → (R × GaussianRawTail m) → ℝ)
    (hc : ∀ k, MemLp (c k) 2 (γ.prod (rawLaterLaw gaussianPairMeasure m))) :
    MemLp (hybridRawPolynomial b m c) 2 (hybridRawMeasure γ b m) :=
  memLp_separated_sum _ _ (physicalHeadScore (fun _ : Fin m => b)) c (physicalHeadScore_memLp _) hc

@[expose] noncomputable def hybridRawLp (b : Bool) (m : ℕ)
    (c : (Fin m → Fin 3) → (R × GaussianRawTail m) → ℝ)
    (hc : ∀ k, MemLp (c k) 2 (γ.prod (rawLaterLaw gaussianPairMeasure m))) :
    ((Fin m → RoleHybridSite b) × (R × GaussianRawTail m)) →₂[hybridRawMeasure γ b m] ℝ :=
  (hybridRawPolynomial_memLp γ b m c hc).toLp _

theorem hybridRawLp_norm_sq (b : Bool) (m : ℕ)
    (c : (Fin m → Fin 3) → (R × GaussianRawTail m) → ℝ)
    (hc : ∀ k, MemLp (c k) 2 (γ.prod (rawLaterLaw gaussianPairMeasure m))) :
    ‖hybridRawLp γ b m c hc‖^2 = ∑ h, ∫ x, (c h x)^2 ∂(γ.prod (rawLaterLaw gaussianPairMeasure m)) := by
  rw [lp2_norm_sq_eq_integral_sq]
  calc
    _ = ∫ x, (hybridRawPolynomial b m c x)^2 ∂hybridRawMeasure γ b m :=
      integral_congr_ae (((hybridRawPolynomial_memLp γ b m c hc).coeFn_toLp).fun_comp fun x => x^2)
    _ = _ := finiteHead_integral_sq _ _ _ _ (physicalHeadScore_memLp _) hc (physicalHeadScore_gram _)

theorem hybridRawLp_norm_eq (b b' : Bool) (m : ℕ)
    (c : (Fin m → Fin 3) → (R × GaussianRawTail m) → ℝ)
    (hc : ∀ k, MemLp (c k) 2 (γ.prod (rawLaterLaw gaussianPairMeasure m))) :
    ‖hybridRawLp γ b m c hc‖ = ‖hybridRawLp γ b' m c hc‖ := by
  have he := (hybridRawLp_norm_sq γ b m c hc).trans (hybridRawLp_norm_sq γ b' m c hc).symm
  nlinarith [norm_nonneg (hybridRawLp γ b m c hc),norm_nonneg (hybridRawLp γ b' m c hc)]

#print axioms hybridRawRead_preserving
#print axioms hybridRawLp_norm_eq
end Green17.PhaseHaar
