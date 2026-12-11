module
public import Green17.HybridRawScoreModel
public import Green17.ConditionalHeadL2
public import Green17.FiniteHybridCompletion

public section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace Green17.PhaseHaar
open Green17.PrefixHitting Green17.SymmetricChaos

variable {R : Type*} [MeasurableSpace R]
variable (γ : Measure R) [IsProbabilityMeasure γ]

abbrev RawCoefficientFamily (m : ℕ) (R : Type*) :=
  (Fin m → Fin 3) → (R × GaussianRawTail m) → ℝ

@[expose] noncomputable def averagedTailCoefficient {m : ℕ} (c : RawCoefficientFamily m R)
    (h : Fin m → Fin 3) (z : R) : ℝ :=
  ∫ y, c h (z,y) ∂rawLaterLaw gaussianPairMeasure m

theorem averagedTailCoefficient_memLp {m : ℕ} (c : RawCoefficientFamily m R)
    (hm : ∀ h, Measurable (c h))
    (hc : ∀ h, MemLp (c h) 2 (γ.prod (rawLaterLaw gaussianPairMeasure m))) (h : Fin m → Fin 3) :
    MemLp (averagedTailCoefficient c h) 2 γ :=
  integrate_tail_memLp γ (rawLaterLaw gaussianPairMeasure m) (c h) (hm h) (hc h)

theorem averagedGaussianPrefix_condExp (m : ℕ) (c : RawCoefficientFamily m R)
    (hm : ∀ h, Measurable (c h))
    (hc : ∀ h, MemLp (c h) 2 (γ.prod (rawLaterLaw gaussianPairMeasure m)))
    (f : RoleRawSpace R true → ℝ) (hf : MemLp f 2 (roleRawProd γ true))
    (he : f =ᵐ[roleRawProd γ true] hybridRawPolynomial true m c ∘ hybridRawRead m) :
    (condExpL2 ℝ ℝ ((rawResidHeadFiltration (R := R) (B := ℝ × ℝ)).le m) (hf.toLp f) :
        (RoleRawSpace R true) →₂[roleRawProd γ true] ℝ) =
      infinitePrefixLp γ true m (averagedTailCoefficient c) (averagedTailCoefficient_memLp γ c hm hc) := by
  let μ := roleRawProd γ true
  let α := Measure.pi (fun _ : Fin m => gaussianPairMeasure)
  let β := rawLaterLaw gaussianPairMeasure m
  let read := rawResidSplit (R := R) (B := ℝ × ℝ) m
  have hr : MeasurePreserving read μ ((γ.prod α).prod β) :=
    rawResidSplit_preserving gaussianPairMeasure γ m
  let s := physicalHeadScore (fun _ : Fin m => true)
  have hs (k) : Measurable (s k) := by
    unfold s physicalHeadScore
    exact Finset.measurable_prod _ fun i _ =>
      (measurable_roleHybridSiteMode true (k i)).comp (measurable_pi_apply i)
  let F (z : (R × (Fin m → ℝ × ℝ)) × GaussianRawTail m) :=
    ∑ k, s k z.1.2 * c k (z.1.1,z.2)
  let swap := (Measure.measurePreserving_swap (μ := γ) (ν := α)).prod (MeasurePreserving.id β)
  let mp := (measurePreserving_prodAssoc α γ β).comp swap
  have hFi : Integrable F ((γ.prod α).prod β) :=
    ((hybridRawPolynomial_memLp γ true m c hc).comp_measurePreserving mp).integrable one_le_two
  have H := condExp_read_prefix_polynomial μ γ α β read hr s c hs hm
    (fun k => (hc k).integrable one_le_two) hFi
  apply Lp.ext
  have hce := hf.condExpL2_ae_eq_condExp (𝕜 := ℝ) ((rawResidHeadFiltration (R := R) (B := ℝ × ℝ)).le m)
  apply hce.trans
  have hfEq : f =ᵐ[μ] F ∘ read := he
  refine (condExp_congr_ae hfEq).trans ?_
  exact H.trans (infinitePrefixLp_ae γ true m (averagedTailCoefficient c)
    (averagedTailCoefficient_memLp γ c hm hc)).symm

/-- The Gaussian averages converge in L²; the identical finite score
isometries give an all-ternary residual feature in L² as well. -/
theorem exists_infiniteTernaryPrefix_completion
    (c : ∀ m, RawCoefficientFamily m R) (hm : ∀ m h, Measurable (c m h))
    (hc : ∀ m h, MemLp (c m h) 2 (γ.prod (rawLaterLaw gaussianPairMeasure m)))
    (f : RoleRawSpace R true → ℝ) (hf : Measurable f)
    (hL : MemLp f 2 (roleRawProd γ true))
    (he : ∀ m, f =ᵐ[roleRawProd γ true] hybridRawPolynomial true m (c m) ∘ hybridRawRead m) :
    ∃ Z : RoleRawSpace R false →₂[roleRawProd γ false] ℝ,
      Tendsto (fun m => infinitePrefixLp γ false m (averagedTailCoefficient (c m))
        (averagedTailCoefficient_memLp γ (c m) (hm m) (hc m))) atTop (𝓝 Z) ∧
      Tendsto (fun m => infinitePrefixLp γ true m (averagedTailCoefficient (c m))
        (averagedTailCoefficient_memLp γ (c m) (hm m) (hc m))) atTop (𝓝 (hL.toLp f)) := by
  let H := rawResidHeadFiltration (R := R) (B := ℝ × ℝ)
  have h := tendsto_condExpL2_exhausting (roleRawProd γ true) H rawResidHeadFiltration_exhausts
    f hf.stronglyMeasurable hL
  have hE (m : ℕ) := averagedGaussianPrefix_condExp γ m (c m) (hm m) (hc m) f hL (he m)
  simp_rw [H,hE] at h
  obtain ⟨Z,hZ⟩ := finiteHybrid_terminal_limit _ _ _ h (fun n m hnm =>
    infinitePrefixLp_isometry_dist γ false true hnm _ _ _ _)
  exact ⟨Z,hZ,h⟩

#print axioms exists_infiniteTernaryPrefix_completion
end Green17.PhaseHaar
