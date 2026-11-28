module
public import Green17.TernaryReplacementError

public section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace Green17.PhaseHaar
open Green17.PrefixHitting Green17.SymmetricChaos

variable (ξ γ : Measure (ℕ → ℝ)) [IsProbabilityMeasure ξ] [IsProbabilityMeasure γ]
variable (j : Fin 3) (hj : MeasurePreserving (residualRoleProductRead j) ξ (roleRawProd γ true))

@[expose] noncomputable def jointHybridRealization (m : ℕ) (c : RawCoefficientFamily m (ℕ → ℝ))
    (hc : ∀ k, MemLp (c k) 2 (γ.prod (rawLaterLaw gaussianPairMeasure m))) :
    JointRawResidualSpace →₂[ξ.prod rawJointWordLaw] ℝ :=
  Lp.compMeasurePreserving (mixedTernaryTerminalRead m j)
    (mixedTernaryTerminalRead_preserving ξ γ m j hj) (hybridRawLp γ false m c hc)

@[expose] noncomputable def jointTerminalPull :
    (ResidualWord false →₂[roleRawProd γ false] ℝ) →ₗᵢ[ℝ]
      (JointRawResidualSpace →₂[ξ.prod rawJointWordLaw] ℝ) :=
  Lp.compMeasurePreservingₗᵢ ℝ (fullTernaryTerminalRead j)
    (fullTernaryTerminalRead_preserving ξ γ j hj)

theorem jointHybridRealization_ae (m : ℕ)
    (c : RawCoefficientFamily m (ℕ → ℝ))
    (hc : ∀ k, MemLp (c k) 2 (γ.prod (rawLaterLaw gaussianPairMeasure m))) :
    (jointHybridRealization ξ γ j hj m c hc : JointRawResidualSpace → ℝ) =ᵐ[ξ.prod rawJointWordLaw]
      hybridRawPolynomial false m c ∘ mixedTernaryTerminalRead m j := by
  let mp := mixedTernaryTerminalRead_preserving ξ γ m j hj
  exact (Lp.coeFn_compMeasurePreserving (hybridRawLp γ false m c hc) mp).trans
    (mp.quasiMeasurePreserving.ae_eq_comp (hybridRawPolynomial_memLp γ false m c hc).coeFn_toLp)

theorem jointHybridRealization_error (m : ℕ) (c : RawCoefficientFamily m (ℕ → ℝ))
    (hm : ∀ h, Measurable (c h))
    (hc : ∀ h, MemLp (c h) 2 (γ.prod (rawLaterLaw gaussianPairMeasure m)))
    (f : ResidualWord true → ℝ) (hf : MemLp f 2 (roleRawProd γ true))
    (he : f =ᵐ[roleRawProd γ true] hybridRawPolynomial true m c ∘ hybridRawRead m) :
    ‖jointHybridRealization ξ γ j hj m c hc -
      jointTerminalPull ξ γ j hj (infinitePrefixLp γ false m (averagedTailCoefficient c)
        (averagedTailCoefficient_memLp γ c hm hc))‖ =
      ‖hf.toLp f - infinitePrefixLp γ true m (averagedTailCoefficient c)
        (averagedTailCoefficient_memLp γ c hm hc)‖ := by
  let p := jointHybridRealization ξ γ j hj m c hc
  let q := jointTerminalPull ξ γ j hj (infinitePrefixLp γ false m (averagedTailCoefficient c)
      (averagedTailCoefficient_memLp γ c hm hc))
  let k := jointHybridRealization ξ γ j hj m (tailCentered c) (tailCentered_memLp γ c hm hc)
  have hk : p - q = k := by
    apply Lp.ext
    have hp := jointHybridRealization_ae ξ γ j hj m c hc
    have hk := jointHybridRealization_ae ξ γ j hj m (tailCentered c) (tailCentered_memLp γ c hm hc)
    let Q := infinitePrefixLp γ false m (averagedTailCoefficient c)
      (averagedTailCoefficient_memLp γ c hm hc)
    let mp := fullTernaryTerminalRead_preserving ξ γ j hj
    have hq := (Lp.coeFn_compMeasurePreserving Q mp).trans
      (mp.quasiMeasurePreserving.ae_eq_comp (infinitePrefixLp_ae γ false m _ _))
    filter_upwards [Lp.coeFn_sub p q,hp,hk,hq] with x hx hpx hkx hqx
    rw [hx]
    change jointHybridRealization ξ γ j hj m c hc x - q x =
      jointHybridRealization ξ γ j hj m (tailCentered c) (tailCentered_memLp γ c hm hc) x
    rw [hpx,hkx]
    change q x = _ at hqx
    rw [hqx]
    simp only [Function.comp_apply,hybridRawPolynomial_center_value]
    rfl
  change ‖p-q‖ = _
  rw [hk]
  unfold k jointHybridRealization
  rw [Lp.norm_compMeasurePreserving]
  exact norm_hybridCentered_eq_gaussian_projection γ m c hm hc f hf he

#print axioms jointHybridRealization_error
end Green17.PhaseHaar
