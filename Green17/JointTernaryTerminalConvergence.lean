module
public import Green17.HybridTerminalL2Compare

public section
open Filter MeasureTheory
open scoped Topology BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.PrefixHitting

variable (ξ γ : Measure (ℕ → ℝ)) [IsProbabilityMeasure ξ] [IsProbabilityMeasure γ]
variable (H : ∀ j, MeasurePreserving (residualRoleProductRead j) ξ (roleRawProd γ true))

include H in
/-- On the actual joint three-role space the finite replacements converge
to the common all-ternary feature, rather than just to an unidentified law. -/
theorem exists_jointTernaryTerminal_L2
    (c : ∀ m, RawCoefficientFamily m (ℕ → ℝ)) (hm : ∀ m h, Measurable (c m h))
    (hc : ∀ m h, MemLp (c m h) 2 (γ.prod (rawLaterLaw gaussianPairMeasure m)))
    (f : ResidualWord true → ℝ) (hf : Measurable f) (hL : MemLp f 2 (roleRawProd γ true))
    (he : ∀ m, f =ᵐ[roleRawProd γ true] hybridRawPolynomial true m (c m) ∘ hybridRawRead m) :
    ∃ z : ResidualWord false →₂[roleRawProd γ false] ℝ, ∀ j,
      Tendsto (fun m => jointHybridRealization ξ γ j (H j) m (c m) (hc m))
        atTop (𝓝 (jointTerminalPull ξ γ j (H j) z)) := by
  obtain ⟨z,hF,hG⟩ := exists_infiniteTernaryPrefix_completion γ c hm hc f hf hL he
  refine ⟨z,fun j => ?_⟩
  let T := jointTerminalPull ξ γ j (H j)
  let G m := infinitePrefixLp γ true m (averagedTailCoefficient (c m))
    (averagedTailCoefficient_memLp γ (c m) (hm m) (hc m))
  let A m := T (infinitePrefixLp γ false m (averagedTailCoefficient (c m))
    (averagedTailCoefficient_memLp γ (c m) (hm m) (hc m)))
  let V m := jointHybridRealization ξ γ j (H j) m (c m) (hc m)
  have hA : Tendsto A atTop (𝓝 (T z)) := T.continuous.continuousAt.tendsto.comp hF
  have hD (m : ℕ) : dist (V m) (A m) = dist (G m) (hL.toLp f) := by
    rw [dist_comm (G m),dist_eq_norm,dist_eq_norm]
    exact jointHybridRealization_error ξ γ j (H j) m (c m) (hm m) (hc m) f hL (he m)
  have h0 : Tendsto (fun m => dist (V m) (A m)) atTop (𝓝 0) := by
    simp_rw [hD]
    exact tendsto_iff_dist_tendsto_zero.mp hG
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ => 0)
    (h := fun m => dist (V m) (A m) + dist (A m) (T z))
  · exact tendsto_const_nhds
  · simpa only [add_zero] using h0.add (tendsto_iff_dist_tendsto_zero.mp hA)
  · exact fun _ => dist_nonneg
  · exact fun m => dist_triangle (V m) (A m) (T z)

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem continuous_lpSmoothPhaseIntegral (t : ℝ) :
    Continuous (fun f : Ω →₂[μ] ℝ => ∫ x, smoothPhase t (f x) ∂μ) := by
  apply (LipschitzWith.continuous
    (K := ‖t‖₊) (f := fun f : Ω →₂[μ] ℝ => ∫ x, smoothPhase t (f x) ∂μ))
  apply LipschitzWith.of_dist_le_mul
  intro f g
  simp only [dist_eq_norm]
  exact norm_integral_smoothPhase_sub_le t f g

theorem lp_finite_smoothPhase_tendsto {I J : Type*} (u : Filter I) (s : Finset J)
    (f : J → I → Ω →₂[μ] ℝ) (z : J → Ω →₂[μ] ℝ) (h : ∀ j ∈ s, Tendsto (f j) u (𝓝 (z j)))
    (β : J → ℝ) (t : ℝ) :
    Tendsto (fun i => ∫ x, smoothPhase t ((∑ j ∈ s, β j • f j i) x) ∂μ) u
      (𝓝 (∫ x, smoothPhase t ((∑ j ∈ s, β j • z j) x) ∂μ)) :=
  (continuous_lpSmoothPhaseIntegral μ t).continuousAt.tendsto.comp
    (tendsto_finsetSum _ fun j hj => (h j hj).const_smul (β j))

#print axioms exists_jointTernaryTerminal_L2
#print axioms lp_finite_smoothPhase_tendsto
end Green17.PhaseHaar
