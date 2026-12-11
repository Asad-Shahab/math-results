module
public import Green17.PhaseLipschitzUniqueness
public import Green17.PhaseEmpiricalMixing

/-! Finite test laws inherit exact Haar independence at a weak limit. The
approximation condition accommodates features with tight orthogonal degrees. -/
public section
open MeasureTheory Filter Set BoundedContinuousFunction
open scoped BigOperators Topology NNReal
namespace Green17.PhaseHaar

variable {G S J : Type*} [AddCommGroup G] [Countable G] [Fintype J] {N : ℕ → ℕ}
variable (F : G →+ (S → ScalarPhaseArray N)) (D : Set (Fin 3 → S))
variable [Fintype D] [MeasurableSpace D] [MeasurableSingletonClass D]
variable (μ : Measure D) [IsProbabilityMeasure μ]

@[expose] noncomputable def empiricalPhaseFeatures
    (y : (n : ℕ) → (Fin (N n) → D) → (J → ℂ)) (n : ℕ) :
    ProbabilityMeasure (phaseDual (phaseResonance F D) × (J → ℂ)) :=
  ⟨(Measure.pi fun _ : Fin (N n) => μ).map (fun x => (wordPhase F D n x,y n x)),
    (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr inferInstance⟩

omit [Countable G] in
theorem empiricalPhaseFeatures_mixed
    (y : (n : ℕ) → (Fin (N n) → D) → (J → ℂ)) (n : ℕ) (a : Fin 3 → G)
    (g : (J → ℂ) →ᵇ ℝ) :
    (∫ z, g z.2 • phaseTest (phaseResonance F D) a z.1 ∂(empiricalPhaseFeatures F D μ y n).val) =
    ∫ x : Fin (N n) → D, (AddCircle.toCircle ((wordPhase F D n x).val a) : ℂ) * (g (y n x) : ℂ)
      ∂(Measure.pi fun _ => μ) := by
  have h : Measurable (fun z : phaseDual (phaseResonance F D) × (J → ℂ) =>
      g z.2 • phaseTest (phaseResonance F D) a z.1) :=
    (g.continuous.measurable.comp measurable_snd).smul
      ((phaseTest (phaseResonance F D) a).continuous.measurable.comp measurable_fst)
  change (∫ z, g z.2 • phaseTest (phaseResonance F D) a z.1
    ∂((Measure.pi fun _ => μ).map (fun x => (wordPhase F D n x,y n x)))) = _
  rw [integral_map (measurable_of_finite _).aemeasurable h.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [Complex.real_smul,mul_comm]

private theorem dist_le_sqrt_sum {J : Type*} [Fintype J] (x y : J → ℂ) :
    dist x y ≤ Real.sqrt (∑ j, ‖x j - y j‖ ^ 2) := by
  apply (dist_pi_le_iff (Real.sqrt_nonneg _)).2
  intro j
  rw [dist_eq_norm,Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact Finset.single_le_sum (fun k _ => sq_nonneg ‖x k-y k‖) (Finset.mem_univ j)

set_option backward.isDefEq.respectTransparency false in
omit [Countable G] in
theorem empiricalPhaseFeatures_finite_mixed_zero {M : Type*}
    (U : Ultrafilter ℕ) (K : AddSubgroup (ScalarPhaseArray N))
    (hK : ∀ a ∈ K, a ∈ boundedPhaseSubgroup N U → a = 0)
    (hF : ∀ g s, F g s ∈ K)
    (o : D) (ho : ∀ g j, F g (o.val j) = 0)
    (hμ : ∀ d : D, 0 < μ.real {d})
    (m : ℕ → J → Finset M) (φ : (n : ℕ) → J → M → (Fin (N n) → D) → ℂ)
    (support : (n : ℕ) → J → M → Finset (Fin (N n)))
    (horth : ∀ n j b, b ∈ m n j → ∀ c, c ∈ m n j → b ≠ c →
      ∑ x : Fin (N n) → D, (coordinateProductWeight (fun _ d => μ.real {d}) x : ℂ) *
        (φ n j b x * star (φ n j c x)) = 0)
    (hmode : ∀ n j b, b ∈ m n j → ∀ x y : Fin (N n) → D,
      (∀ i ∈ support n j b, x i = y i) → φ n j b x = φ n j b y)
    (B : ℝ) (hbudget : ∀ᶠ n in (U : Filter ℕ), (∑ i, mixedCoordinateInfluence
      (fun _ d => μ.real {d}) (m n) (φ n) (support n) i) ≤ B)
    (a : Fin 3 → G) (ha : a ∉ phaseResonance F D)
    (g : (J → ℂ) →ᵇ ℝ) (L : ℝ≥0) (hg : LipschitzWith L g) :
    Tendsto (fun n => ∫ z, g z.2 • phaseTest (phaseResonance F D) a z.1
      ∂(empiricalPhaseFeatures F D μ (fun n x j => ∑ b ∈ m n j, φ n j b x) n).val)
      (U : Filter ℕ) (𝓝 0) := by
  let b := max 1 ‖g‖
  have hb : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let T (x : J → ℂ) : ℂ := (b⁻¹ : ℝ) * (g x : ℂ)
  have hT (x : J → ℂ) : ‖T x‖ ≤ 1 := by
    rw [show T x = ((b⁻¹ : ℝ) : ℂ) * (g x : ℂ) from rfl,norm_mul,Complex.norm_real,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hb.le)]
    exact (mul_le_mul_of_nonneg_left ((norm_coe_le_norm g x).trans (le_max_right _ _))
      (inv_nonneg.mpr hb.le)).trans_eq (inv_mul_cancel₀ hb.ne')
  have hLip (x y : J → ℂ) :
      ‖T x - T y‖ ≤ (b⁻¹ * L) * Real.sqrt (∑ j, ‖x j - y j‖ ^ 2) := by
    change ‖((b⁻¹ : ℝ) : ℂ) * (g x : ℂ) - ((b⁻¹ : ℝ) : ℂ) * (g y : ℂ)‖ ≤ _
    rw [← mul_sub,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hb.le),mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hg.dist_le_mul x y).trans
      (mul_le_mul_of_nonneg_left (dist_le_sqrt_sum x y) L.coe_nonneg))
        (inv_nonneg.mpr hb.le)
  have h := empirical_nonresonant_mixed_tendsto F D μ U K hK hF o ho hμ a ha
    m φ support T (b⁻¹ * L) (mul_nonneg (inv_nonneg.mpr hb.le) L.coe_nonneg)
    hT hLip horth hmode B hbudget
  simp_rw [mixedMoment_eq_empirical_integral] at h
  have h' := (tendsto_const_nhds (x := (b : ℂ)) (f := (U : Filter ℕ))).mul h
  rw [mul_zero] at h'
  apply h'.congr'
  apply Eventually.of_forall
  intro n
  let f (x : Fin (N n) → D) : ℂ := AddCircle.toCircle ((wordPhase F D n x).val a)
  let y (x : Fin (N n) → D) (j : J) := ∑ k ∈ m n j, φ n j k x
  change (b : ℂ) * (∫ x, f x * T (y x) ∂(Measure.pi fun _ => μ)) = _
  refine Eq.trans (integral_const_mul (μ := Measure.pi fun _ => μ) (b : ℂ) _).symm ?_
  refine Eq.trans ?_ (empiricalPhaseFeatures_mixed F D μ (fun n x j => ∑ k ∈ m n j, φ n j k x) n a g).symm
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change (b : ℂ) * (f x * (((b⁻¹ : ℝ) : ℂ) * (g (y x) : ℂ))) = f x * (g (y x) : ℂ)
  rw [Complex.ofReal_inv]
  calc
    _ = (b : ℂ) * (b : ℂ)⁻¹ * (f x * (g (y x) : ℂ)) := by ring
    _ = _ := by simp [hb.ne']

#print axioms empiricalPhaseFeatures_finite_mixed_zero
end Green17.PhaseHaar
