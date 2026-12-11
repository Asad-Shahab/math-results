module
public import Green17.AmbientWickExpression

public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Green17.SymmetricChaos
open HermiteProduct

variable {I : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]

/-- Any physical feature admitting arbitrarily accurate Wick-span
approximations is realized as an L² function of the same countable model. -/
theorem ambient_wick_completion_controlled
    (U : Ultrafilter I) (D : ℕ → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : AmbientMarginals ιs U D B ν)
    (X : ∀ i, (ιs i → ℝ) →₂[std (ιs i)] ℝ)
    (E : ℕ → AmbientWickExpression) (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hclose : ∀ n, ∀ᶠ i in (U : Filter I), dist ((E n).physical ιs D B i) (X i) ≤ ε n) :
    ∃ V : (ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ,
      (∃ v : ℕ → ((ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ),
        (∀ n, (v n : (ℕ → ℝ) → ℝ) =ᵐ[(ν : Measure (ℕ → ℝ))] (E n).eval ιs U D B) ∧
        Tendsto v atTop (𝓝 V) ∧ ∀ n, dist (v n) V ≤ ε n) ∧
      ∀ t : ℝ, Tendsto (fun i => ∫ x, smoothPhase t (X i x) ∂std (ιs i))
        (U : Filter I) (𝓝 (∫ x, smoothPhase t (V x) ∂(ν : Measure (ℕ → ℝ)))) := by
  choose v hvae _ using fun n => AmbientWickExpression.exists_L2 ιs U D hD B hB ν hν (E n)
  have hdist (m n : ℕ) : dist (v m) (v n) ≤ ε m + ε n := by
    apply le_of_tendsto
      (AmbientWickExpression.dist_limit ιs U D hD B hB ν hν (E m) (E n)
        (v m) (v n) (hvae m) (hvae n))
    filter_upwards [hclose m,hclose n] with i hm hn
    refine (dist_triangle _ (X i) _).trans ?_
    rw [dist_comm (X i)]
    exact add_le_add hm hn
  have hc : CauchySeq v := by
    apply Metric.cauchySeq_iff.2
    intro η hη
    refine (eventually_atTop.1 (hε.eventually (gt_mem_nhds (half_pos hη)))).imp ?_
    intro N hN m hm n hn
    exact (hdist m n).trans_lt (by linarith [hN m hm,hN n hn])
  obtain ⟨V,hV⟩ := cauchySeq_tendsto_of_complete hc
  have hdistV (n : ℕ) : dist (v n) V ≤ ε n := by
    apply le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := v n)).dist hV)
      (show Tendsto (fun m => ε n + ε m) atTop (𝓝 (ε n)) from by
        simpa using (tendsto_const_nhds (x := ε n)).add hε)
    exact .of_forall fun m => hdist n m
  refine ⟨V, ⟨v,hvae,hV,hdistV⟩, fun t => ?_⟩
  let A (i : I) := ∫ x, smoothPhase t (X i x) ∂std (ιs i)
  let P (n : ℕ) (i : I) := ∫ x, smoothPhase t ((E n).physical ιs D B i x) ∂std (ιs i)
  let Q (a : (ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ) :=
    ∫ x, smoothPhase t (a x) ∂(ν : Measure (ℕ → ℝ))
  change Tendsto A (U : Filter I) (𝓝 (Q V))
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  have hεt : Tendsto (fun n => ‖t‖ * ε n) atTop (𝓝 0) := by
    simpa using hε.const_mul ‖t‖
  obtain ⟨n,hn⟩ := (hεt.eventually (gt_mem_nhds (show 0 < η / 3 by positivity))).exists
  have hP : Tendsto (P n) (U : Filter I) (𝓝 (Q (v n))) :=
    AmbientWickExpression.phase_tendsto ιs U D hD B hB ν hν (E n) (v n) (hvae n) t
  filter_upwards [hclose n, Metric.tendsto_nhds.1 hP (η/3) (by positivity)] with i hi hj
  letI : IsProbabilityMeasure (std (ιs i)) := inferInstanceAs
    (IsProbabilityMeasure (Measure.pi (fun _ : ιs i => gaussianReal 0 1)))
  have hAP : dist (A i) (P n i) ≤ ‖t‖ * ε n := by
    rw [dist_comm (A i), dist_eq_norm]
    exact (norm_integral_smoothPhase_sub_le t ((E n).physical ιs D B i) (X i)).trans
      (mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hi) (norm_nonneg _))
  have hQ : dist (Q (v n)) (Q V) ≤ ‖t‖ * ε n := by
    rw [dist_eq_norm]
    exact (norm_integral_smoothPhase_sub_le t (v n) V).trans
      (mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hdistV n) (norm_nonneg _))
  apply (dist_triangle _ (P n i) _).trans_lt
  have hh := dist_triangle (P n i) (Q (v n)) (Q V)
  linarith

theorem ambient_wick_completion
    (U : Ultrafilter I) (D : ℕ → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : AmbientMarginals ιs U D B ν)
    (X : ∀ i, (ιs i → ℝ) →₂[std (ιs i)] ℝ)
    (E : ℕ → AmbientWickExpression) (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hclose : ∀ n, ∀ᶠ i in (U : Filter I), dist ((E n).physical ιs D B i) (X i) ≤ ε n) :
    ∃ V : (ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ,
      ∀ t : ℝ, Tendsto (fun i => ∫ x, smoothPhase t (X i x) ∂std (ιs i))
        (U : Filter I) (𝓝 (∫ x, smoothPhase t (V x) ∂(ν : Measure (ℕ → ℝ)))) := by
  obtain ⟨V,_,hV⟩ := ambient_wick_completion_controlled ιs U D hD B hB ν hν X E ε hε hclose
  exact ⟨V,hV⟩

#print axioms ambient_wick_completion_controlled
#print axioms ambient_wick_completion
end Green17.SymmetricChaos
