module
public import Green17.PrimitiveWickApproximation

public section
open MeasureTheory Filter WithLp
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos
open HermiteProduct

theorem norm_integral_std_L2_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) →₂[std ι] ℝ) :
    ‖∫ x, (f : (ι → ℝ) → ℝ) x ∂std ι‖ ≤ ‖f‖ := by
  let one : (ι → ℝ) →₂[std ι] ℝ := constChaosL2 1
  have hOne : ‖one‖ ≤ 1 := by
    refine (norm_chaosL2_le _).trans ?_
    change Real.sqrt ((Nat.factorial 0 : ℕ) : ℝ) * wordNorm (fun _ : Fin 0 → ι => (1:ℝ)) ≤ 1
    norm_num [wordNorm]
  have hinner : ⟪one, f⟫_ℝ = ∫ x, (f : (ι → ℝ) → ℝ) x ∂std ι := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [chaosL2_zero_const (ι := ι) 1] with x hx
    change ((f : (ι → ℝ) → ℝ) x) * (one : (ι → ℝ) → ℝ) x = _
    change (one : (ι → ℝ) → ℝ) x = 1 at hx
    rw [hx,mul_one]
  rw [← hinner]
  exact (norm_inner_le_norm _ _).trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hOne (norm_nonneg f))

variable {I J : Type*} (ιs : I → Type*)
variable [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]

theorem primitiveWick_integrable (U : Ultrafilter I) (D : J → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (L : List J) (i : I) :
    Integrable (fun x : ιs i → ℝ =>
      covarianceWick (primitiveListCovariance ιs U D B)
        (fun j => chaos ((B j).val i).val.ofLp x) L) (std (ιs i)) := by
  letI : IsProbabilityMeasure (std (ιs i)) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi
      (fun _ : ιs i => ProbabilityTheory.gaussianReal 0 1)))
  obtain ⟨F,_,hae,_⟩ := primitiveWickPolynomial_approx ιs U D hD B hB L
  exact ((Lp.memLp (F i)).integrable (by norm_num)).congr (hae i)

theorem primitiveWick_mean_limit (U : Ultrafilter I) (D : J → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (L : List J) :
    Tendsto (fun i => ∫ x : ιs i → ℝ,
      covarianceWick (primitiveListCovariance ιs U D B)
        (fun j => chaos ((B j).val i).val.ofLp x) L ∂std (ιs i))
      (U : Filter I) (𝓝 (if L = [] then 1 else 0)) := by
  classical
  cases L with
  | nil =>
    have h (i : I) : (∫ x : ιs i → ℝ, (1:ℝ) ∂std (ιs i)) = 1 := by
      letI : IsProbabilityMeasure (std (ιs i)) :=
        inferInstanceAs (IsProbabilityMeasure (Measure.pi
          (fun _ : ιs i => ProbabilityTheory.gaussianReal 0 1)))
      simp
    simpa only [covarianceWick_nil,h,ite_true] using
      (tendsto_const_nhds : Tendsto (fun _ : I => (1:ℝ)) (U : Filter I) (𝓝 1))
  | cons j L =>
    simp only [List.cons_ne_nil, ite_false]
    obtain ⟨F,_,hae,hlim⟩ := primitiveWickPolynomial_approx ιs U D hD B hB (j::L)
    apply tendsto_zero_iff_norm_tendsto_zero.2
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    exact Filter.Eventually.of_forall fun i => by
      letI : IsProbabilityMeasure (std (ιs i)) :=
        inferInstanceAs (IsProbabilityMeasure (Measure.pi
          (fun _ : ιs i => ProbabilityTheory.gaussianReal 0 1)))
      let W := canonicalListWickL2 D (fun b => ((B b).val i).val.ofLp) (j::L)
      have hzero : (∫ x, (W : (ιs i → ℝ) → ℝ) x ∂std (ιs i)) = 0 :=
        canonicalWickL2_mean_nonempty _ _ ⟨0, hD j⟩
      have hdiff :
          (∫ x, ((F i - W : (ιs i → ℝ) →₂[std (ιs i)] ℝ) : (ιs i → ℝ) → ℝ) x ∂std (ιs i)) =
          ∫ x, (F i : (ιs i → ℝ) → ℝ) x ∂std (ιs i) := by
        calc
          _ = ∫ x, (F i : (ιs i → ℝ) → ℝ) x - (W : (ιs i → ℝ) → ℝ) x ∂std (ιs i) :=
            integral_congr_ae (Lp.coeFn_sub (F i) W)
          _ = (∫ x, (F i : (ιs i → ℝ) → ℝ) x ∂std (ιs i)) -
              (∫ x, (W : (ιs i → ℝ) → ℝ) x ∂std (ιs i)) :=
            integral_sub ((Lp.memLp (F i)).integrable (by norm_num))
              ((Lp.memLp W).integrable (by norm_num))
          _ = _ := by rw [hzero,sub_zero]
      rw [← integral_congr_ae (hae i), ← hdiff]
      exact norm_integral_std_L2_le _

#print axioms primitiveWick_mean_limit
end Green17.SymmetricChaos
