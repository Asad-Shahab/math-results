module
public import Green17.JointHybridTerminalRead
public import Green17.PhaseL2Transfer

public section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.PrefixHitting

variable (γ : Measure (ℕ → ℝ)) [IsProbabilityMeasure γ]

@[expose] noncomputable def tailCentered {m : ℕ} (c : RawCoefficientFamily m (ℕ → ℝ)) :
    RawCoefficientFamily m (ℕ → ℝ) :=
  fun k z => c k z - averagedTailCoefficient c k z.1

theorem tailCentered_memLp {m : ℕ} (c : RawCoefficientFamily m (ℕ → ℝ))
    (hm : ∀ h, Measurable (c h))
    (hc : ∀ h, MemLp (c h) 2 (γ.prod (rawLaterLaw gaussianPairMeasure m))) (h : Fin m → Fin 3) :
    MemLp (tailCentered c h) 2 (γ.prod (rawLaterLaw gaussianPairMeasure m)) :=
  (hc h).sub ((averagedTailCoefficient_memLp γ c hm hc h).comp_measurePreserving
    (measurePreserving_fst (μ := γ) (ν := rawLaterLaw gaussianPairMeasure m)))

theorem hybridRawPolynomial_center_value (b : Bool) (m : ℕ)
    (c : RawCoefficientFamily m (ℕ → ℝ))
    (q : (Fin m → RoleHybridSite b) × ((ℕ → ℝ) × GaussianRawTail m)) :
    hybridRawPolynomial b m (tailCentered c) q = hybridRawPolynomial b m c q -
      ∑ k, physicalHeadScore (fun _ : Fin m => b) k q.1 * averagedTailCoefficient c k q.2.1 := by
  unfold hybridRawPolynomial tailCentered
  simp_rw [mul_sub,Finset.sum_sub_distrib]

theorem norm_hybridCentered_eq_gaussian_projection (m : ℕ)
    (c : RawCoefficientFamily m (ℕ → ℝ))
    (hm : ∀ h, Measurable (c h))
    (hc : ∀ h, MemLp (c h) 2 (γ.prod (rawLaterLaw gaussianPairMeasure m)))
    (f : ResidualWord true → ℝ) (hf : MemLp f 2 (roleRawProd γ true))
    (he : f =ᵐ[roleRawProd γ true] hybridRawPolynomial true m c ∘ hybridRawRead m) :
    ‖hybridRawLp γ false m (tailCentered c) (tailCentered_memLp γ c hm hc)‖ =
      ‖hf.toLp f - infinitePrefixLp γ true m (averagedTailCoefficient c)
        (averagedTailCoefficient_memLp γ c hm hc)‖ := by
  rw [hybridRawLp_norm_eq γ false true]
  let g := hybridRawLp γ true m (tailCentered c) (tailCentered_memLp γ c hm hc)
  let h := infinitePrefixLp γ true m (averagedTailCoefficient c) (averagedTailCoefficient_memLp γ c hm hc)
  let r := hybridRawRead (R := ℕ → ℝ) m
  let p := hybridRawRead_preserving γ m
  let T :
      (((Fin m → RoleHybridSite true) × ((ℕ → ℝ) × GaussianRawTail m)) →₂[hybridRawMeasure γ true m] ℝ) →ₗᵢ[ℝ]
        (ResidualWord true →₂[roleRawProd γ true] ℝ) := Lp.compMeasurePreservingₗᵢ ℝ r p
  have hg : T g = hf.toLp f - h := by
    apply Lp.ext
    have h1 := Lp.coeFn_compMeasurePreserving g p
    have h2 := p.quasiMeasurePreserving.ae_eq_comp
      (hybridRawPolynomial_memLp γ true m (tailCentered c) (tailCentered_memLp γ c hm hc)).coeFn_toLp
    filter_upwards [h1.trans h2, Lp.coeFn_sub (hf.toLp f) h, hf.coeFn_toLp,
      infinitePrefixLp_ae γ true m _ _,he] with x hx hs hxf hh hfe
    change Lp.compMeasurePreserving (hybridRawRead m) p g x = _
    rw [hx,hs]
    change hybridRawPolynomial true m (tailCentered c) (r x) = (hf.toLp f) x - h x
    rw [hxf,hh,hfe,hybridRawPolynomial_center_value]
    rfl
  change ‖g‖ = ‖hf.toLp f - h‖
  rw [← hg]
  exact (T.norm_map g).symm

#print axioms norm_hybridCentered_eq_gaussian_projection
end Green17.PhaseHaar
