module
public import Green17.PhaseFeatureMeanDistance
public import Green17.PhaseSpectralDegree

/-! Kernel-checked finite-L² and mean-distance approximation of tight unit phases. -/
public section
open scoped BigOperators Topology
namespace Green17.PhaseHaar
open Green17 MeasureTheory Filter
open Classical

theorem complexTernaryCoeff_eq_wordCoeff {n : ℕ} (f : (Fin n → Fin 3) → ℂ)
    (k : Fin n → Fin 3) :
    complexTernaryCoeff f k = ternaryComplexWordCoeff f k := by
  unfold complexTernaryCoeff finiteWeightedInner ternaryComplexWordCoeff
  simp [complexTernaryMode,mul_assoc]

theorem ternaryDegreeProject_error_eq_tail {n : ℕ} (D : ℕ) (f : (Fin n → Fin 3) → ℂ) :
    (∑ x, tensorWordMass ternaryNoiseWeight x * ‖f x - ternaryDegreeProject D f x‖^2) =
      ∑ k : Fin n → Fin 3, if D < ternaryWordDegree k then Complex.normSq (ternaryComplexWordCoeff f k) else 0 := by
  let g (x : Fin n → Fin 3) := f x - ternaryDegreeProject D f x
  change (∑ x, tensorWordMass ternaryNoiseWeight x * ‖g x‖^2) = _
  rw [← ternaryComplexEnergy_parseval g]
  apply Finset.sum_congr rfl
  intro k _
  have h : complexTernaryCoeff g k = complexTernaryCoeff f k -
      complexTernaryCoeff (ternaryDegreeProject D f) k := by
    simp [complexTernaryCoeff,finiteWeightedInner,g,sub_mul,mul_sub,Finset.sum_sub_distrib]
  rw [← complexTernaryCoeff_norm_sq,h]
  simp only [complexTernaryCoeff,ternaryProject_inner_mode]
  by_cases hk : ternaryWordDegree k ≤ D
  · simp [hk,not_lt_of_ge]
  · simpa only [hk,ite_false,sub_zero,lt_of_not_ge hk,ite_true,Complex.sq_norm,complexTernaryCoeff] using
      congrArg Complex.normSq (complexTernaryCoeff_eq_wordCoeff f k)

theorem ternaryCircle_phase_l2_projection_error {n : ℕ}
    (A : Fin n → Fin 3 → AddCircle (1 : ℝ)) (a : Fin 3) (ha : ∀ i, A i a = 0) (D : ℕ) :
    let P (x : Fin n → Fin 3) := ∏ i, (AddCircle.toCircle (A i (x i)) : ℂ)
    (∑ x, tensorWordMass ternaryNoiseWeight x * ‖P x-ternaryDegreeProject D P x‖^2) ≤
      ((2*Real.pi)^2 * ∑ i, ∑ x, ternaryNoiseWeight x * ‖A i x‖^2) / ((D : ℝ)+1) := by
  dsimp only
  rw [ternaryDegreeProject_error_eq_tail]
  exact ternary_circle_phase_degree_tail A a ha D

/-- A finite family of phase-tight unit products has genuine normalized
spectral finite-mode mean-distance approximations under the full joint atom law. -/
theorem circle_phase_features_have_modes {X J : Type*} [Fintype X] [Fintype J]
    [MeasurableSpace X] [MeasurableSingletonClass X] (μ : Measure X) [IsProbabilityMeasure μ]
    (U : Ultrafilter ℕ) (N : ℕ → ℕ) (r : J → X → Fin 3)
    (hr : ∀ j (a : Fin 3), (∑ x : X, if r j x = a then μ.real {x} else 0) = ternaryNoiseWeight a)
    (A : ∀ n, J → Fin (N n) → Fin 3 → AddCircle (1 : ℝ))
    (a : Fin 3) (ha : ∀ n j i, A n j i a = 0)
    (B : ℝ) (_hB : 0 ≤ B)
    (hE : ∀ᶠ n in (U : Filter ℕ), ∀ j, (∑ i, ∑ x, ternaryNoiseWeight x * ‖A n j i x‖^2) ≤ B)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : FeatureModes U N μ J (SpectralIndex N), ∀ᶠ n in (U : Filter ℕ),
      (∫ x : Fin (N n) → X, dist
        (fun j => ∏ i, (AddCircle.toCircle (A n j i (r j (x i))) : ℂ)) (Q.eval n x)
          ∂(Measure.pi fun _ => μ)) < ε := by
  let P (n : ℕ) (j : J) (x : Fin (N n) → Fin 3) : ℂ :=
    ∏ i, (AddCircle.toCircle (A n j i (x i)) : ℂ)
  let η := ε / ((Fintype.card J : ℝ)+1)
  have hη : 0 < η := by positivity
  let C := (2*Real.pi)^2 * B
  obtain ⟨D,hD⟩ := exists_nat_gt (C/η^2)
  have htail : C/((D : ℝ)+1) ≤ η^2 := by
    apply (div_le_iff₀ (by positivity : 0 < (D : ℝ)+1)).mpr
    have H := (div_lt_iff₀ (sq_pos_of_pos hη)).mp hD
    linarith [sq_nonneg η]
  have hb : ∀ᶠ n in (U : Filter ℕ), (∑ j, ∑ u, tensorWordMass ternaryNoiseWeight u * ‖P n j u‖^2) ≤
      Fintype.card J := by
    apply Filter.Eventually.of_forall
    intro n
    have hW : ∑ u : Fin (N n) → Fin 3, tensorWordMass ternaryNoiseWeight u = 1 := by
      unfold tensorWordMass
      rw [← Fintype.prod_sum (fun _ : Fin (N n) => ternaryNoiseWeight)]
      simp [ternaryNoiseWeight]
    simp [P,norm_prod,Circle.norm_coe,hW]
  obtain ⟨Q,hQ⟩ := exists_ternary_projection_featureModes μ U N r hr D P _ hb
  refine ⟨Q,?_⟩
  filter_upwards [hE] with n hn
  have hcoord (j : J) :
      (∑ x : Fin (N n) → X, coordinateProductWeight (fun _ d => μ.real {d}) x *
        ‖P n j (fun i => r j (x i))-Q.eval n x j‖^2) ≤ η^2 := by
    simp only [hQ]
    rw [weighted_role_pullback μ (r j) (hr j) (fun u => ‖P n j u-ternaryDegreeProject D (P n j) u‖^2)]
    refine (ternaryCircle_phase_l2_projection_error (A n j) a (ha n j) D).trans ?_
    apply le_trans _ htail
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left (hn j) (sq_nonneg _)
  apply (integral_feature_dist_le_l2 μ _ _).trans_lt
  calc
    _ ≤ ∑ _j : J, η := Finset.sum_le_sum fun j _ =>
      (Real.sqrt_le_sqrt (hcoord j)).trans_eq (Real.sqrt_sq hη.le)
    _ < ε := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      dsimp [η]
      rw [← mul_div_assoc]
      apply (div_lt_iff₀ (by positivity : (0 : ℝ) < Fintype.card J + 1)).mpr
      nlinarith

/-- Mix genuinely low-degree coordinates and tight multiplicative phase
coordinates in one feature vector; it is not necessary to approximate their
products before invoking Haar independence. -/
theorem mixed_phase_and_low_features_have_modes {X J : Type*} [Fintype X] [Fintype J]
    [MeasurableSpace X] [MeasurableSingletonClass X] (μ : Measure X) [IsProbabilityMeasure μ]
    (U : Ultrafilter ℕ) (N : ℕ → ℕ) (r : J → X → Fin 3)
    (hr : ∀ j (a : Fin 3), (∑ x : X, if r j x = a then μ.real {x} else 0) = ternaryNoiseWeight a)
    (f : ∀ n, J → (Fin (N n) → Fin 3) → ℂ) (D₀ : ℕ) (B E : ℝ)
    (hB : ∀ᶠ n in (U : Filter ℕ), (∑ j, ∑ u, tensorWordMass ternaryNoiseWeight u * ‖f n j u‖^2) ≤ B)
    (hshape : ∀ᶠ n in (U : Filter ℕ), ∀ j,
      (∀ k, D₀ < ternaryWordDegree k → complexTernaryCoeff (f n j) k = 0) ∨
      ∃ (A : Fin (N n) → Fin 3 → AddCircle (1 : ℝ)) (a : Fin 3),
        (∀ i, A i a = 0) ∧
        (∑ i, ∑ x, ternaryNoiseWeight x * ‖A i x‖^2) ≤ E ∧
        f n j = fun x => ∏ i, (AddCircle.toCircle (A i (x i)) : ℂ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : FeatureModes U N μ J (SpectralIndex N), ∀ᶠ n in (U : Filter ℕ),
      (∫ x : Fin (N n) → X, dist (fun j => f n j (fun i => r j (x i))) (Q.eval n x)
        ∂(Measure.pi fun _ => μ)) < ε := by
  let η := ε / ((Fintype.card J : ℝ)+1)
  have hη : 0 < η := by positivity
  let C := (2*Real.pi)^2 * E
  obtain ⟨d,hd⟩ := exists_nat_gt (C/η^2)
  let D := max D₀ d
  have htail : C/((D : ℝ)+1) ≤ η^2 := by
    apply (div_le_iff₀ (by positivity : 0 < (D : ℝ)+1)).mpr
    have H := (div_lt_iff₀ (sq_pos_of_pos hη)).mp hd
    have hh : (d : ℝ) ≤ (D : ℝ) := by exact_mod_cast le_max_right D₀ d
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (sq_nonneg η)]
  obtain ⟨Q,hQ⟩ := exists_ternary_projection_featureModes μ U N r hr D f _ hB
  refine ⟨Q,?_⟩
  filter_upwards [hshape] with n hn
  have hcoord (j : J) :
      (∑ x : Fin (N n) → X, coordinateProductWeight (fun _ d => μ.real {d}) x *
        ‖f n j (fun i => r j (x i))-Q.eval n x j‖^2) ≤ η^2 := by
    simp only [hQ]
    rw [weighted_role_pullback μ (r j) (hr j) (fun u => ‖f n j u-ternaryDegreeProject D (f n j) u‖^2)]
    rcases hn j with hlow | ⟨A,a,ha,hA,hf⟩
    · rw [ternaryDegreeProject_error_eq_tail]
      have hzero (k : Fin (N n) → Fin 3) :
          (if D < ternaryWordDegree k then Complex.normSq (ternaryComplexWordCoeff (f n j) k) else 0) = 0 := by
        split_ifs with hk
        · rw [← complexTernaryCoeff_eq_wordCoeff,hlow k ((le_max_left D₀ d).trans_lt hk)]
          exact map_zero _
        · rfl
      simpa only [hzero,Finset.sum_const_zero] using sq_nonneg η
    · rw [hf]
      refine (ternaryCircle_phase_l2_projection_error A a ha D).trans ?_
      apply le_trans _ htail
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hA (sq_nonneg _)
  apply (integral_feature_dist_le_l2 μ _ _).trans_lt
  calc
    _ ≤ ∑ _j : J, η := Finset.sum_le_sum fun j _ =>
      (Real.sqrt_le_sqrt (hcoord j)).trans_eq (Real.sqrt_sq hη.le)
    _ < ε := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      dsimp [η]
      rw [← mul_div_assoc]
      apply (div_lt_iff₀ (by positivity : (0 : ℝ) < Fintype.card J + 1)).mpr
      nlinarith

#print axioms mixed_phase_and_low_features_have_modes
#print axioms ternaryDegreeProject_error_eq_tail
#print axioms circle_phase_features_have_modes
end Green17.PhaseHaar
