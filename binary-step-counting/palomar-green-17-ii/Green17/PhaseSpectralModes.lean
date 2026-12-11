module
public import Green17.PhaseFiniteTightLimit
public import Green17.TernaryLowDegreeProjection

/-! Explicit ternary spectral modes pulled back to a complete joint atom law. -/
public section
open scoped BigOperators Topology
namespace Green17.PhaseHaar
open Green17 MeasureTheory Filter
open Classical

variable {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
variable (μ : Measure X) [IsProbabilityMeasure μ]

theorem finitePi_integral_eq_weight_sum {n : ℕ} (g : (Fin n → X) → ℝ) :
    (∫ x, g x ∂(Measure.pi fun _ : Fin n => μ)) =
      ∑ x, coordinateProductWeight (fun _ d => μ.real {d}) x * g x := by
  rw [integral_fintype Integrable.of_finite]
  apply Finset.sum_congr rfl
  intro x _
  rw [Measure.real,Measure.pi_singleton,ENNReal.toReal_prod,smul_eq_mul]
  rfl

theorem finitePi_weight_total {n : ℕ} :
    (∑ x : Fin n → X, coordinateProductWeight (fun _ d => μ.real {d}) x) = 1 := by
  simpa using (finitePi_integral_eq_weight_sum μ (fun _ : Fin n → X => 1)).symm

omit [MeasurableSingletonClass X] [IsProbabilityMeasure μ] in
theorem weighted_role_pullback {n : ℕ} (r : X → Fin 3)
    (hr : ∀ a : Fin 3, (∑ x : X, if r x = a then μ.real {x} else 0) = ternaryNoiseWeight a)
    (g : (Fin n → Fin 3) → ℝ) :
    (∑ x : Fin n → X, coordinateProductWeight (fun _ d => μ.real {d}) x *
      g (fun i => r (x i))) = ∑ u, tensorWordMass ternaryNoiseWeight u * g u := by
  unfold coordinateProductWeight
  rw [product_word_role_marginal (fun (_ : Fin n) (x : X) => μ.real {x}) r g]
  simp [hr,tensorWordMass]

omit [MeasurableSingletonClass X] [IsProbabilityMeasure μ] in
theorem weighted_role_pullback_complex {n : ℕ} (r : X → Fin 3)
    (hr : ∀ a : Fin 3, (∑ x : X, if r x = a then μ.real {x} else 0) = ternaryNoiseWeight a)
    (g : (Fin n → Fin 3) → ℂ) :
    (∑ x : Fin n → X, (coordinateProductWeight (fun _ d => μ.real {d}) x : ℂ) *
      g (fun i => r (x i))) = ∑ u, (tensorWordMass ternaryNoiseWeight u : ℂ) * g u := by
  apply Complex.ext
  · simp only [Complex.re_sum,Complex.re_ofReal_mul]
    exact weighted_role_pullback μ r hr (fun u => (g u).re)
  · simp only [Complex.im_sum,Complex.im_ofReal_mul]
    exact weighted_role_pullback μ r hr (fun u => (g u).im)

theorem complexTernaryMode_support {n : ℕ} (k x y : Fin n → Fin 3)
    (h : ∀ i ∈ Finset.univ.filter (fun i => k i ≠ 0), x i = y i) :
    complexTernaryMode k x = complexTernaryMode k y := by
  unfold complexTernaryMode ternaryWordScore
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  by_cases hk : k i = 0
  · simp [hk,ternaryNoiseScore]
  · rw [h i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩)]

omit [MeasurableSingletonClass X] [IsProbabilityMeasure μ] in
theorem pulled_normalized_modes_orthogonal {n : ℕ} (r : X → Fin 3)
    (hr : ∀ a : Fin 3, (∑ x : X, if r x = a then μ.real {x} else 0) = ternaryNoiseWeight a)
    (f : (Fin n → Fin 3) → ℂ) (k l : Fin n → Fin 3) (hne : k ≠ l) :
    ∑ x : Fin n → X, (coordinateProductWeight (fun _ d => μ.real {d}) x : ℂ) *
      ((complexTernaryCoeff f k * complexTernaryMode k (fun i => r (x i))) *
        star (complexTernaryCoeff f l * complexTernaryMode l (fun i => r (x i)))) = 0 := by
  rw [weighted_role_pullback_complex μ r hr (fun u =>
    (complexTernaryCoeff f k * complexTernaryMode k u) *
      star (complexTernaryCoeff f l * complexTernaryMode l u))]
  have h := complexTernaryMode_orthogonal k l
  rw [ite_eq_right hne] at h
  unfold finiteWeightedInner at h
  simp only [star_mul]
  calc
    _ = (complexTernaryCoeff f k * star (complexTernaryCoeff f l)) *
      ∑ u, (tensorWordMass ternaryNoiseWeight u : ℂ) *
        (complexTernaryMode k u * star (complexTernaryMode l u)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [h,mul_zero]

abbrev SpectralIndex (N : ℕ → ℕ) := (n : ℕ) × (Fin (N n) → Fin 3)

theorem ternaryDegreeProject_energy_le {n : ℕ} (D : ℕ) (f : (Fin n → Fin 3) → ℂ) :
    (∑ x, tensorWordMass ternaryNoiseWeight x * ‖ternaryDegreeProject D f x‖^2) ≤
      ∑ x, tensorWordMass ternaryNoiseWeight x * ‖f x‖^2 := by
  rw [ternaryProject_norm,← ternaryComplexEnergy_parseval]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))

omit [MeasurableSingletonClass X] [IsProbabilityMeasure μ] in
/-- Actual normalized spectral truncations furnish the finite-mode witness
required by the tight Haar independence theorem. -/
theorem exists_ternary_projection_featureModes {J : Type*} [Fintype J]
    (U : Ultrafilter ℕ) (N : ℕ → ℕ) (r : J → X → Fin 3)
    (hr : ∀ j (a : Fin 3), (∑ x : X, if r j x = a then μ.real {x} else 0) = ternaryNoiseWeight a)
    (D : ℕ) (f : ∀ n, J → (Fin (N n) → Fin 3) → ℂ) (B : ℝ)
    (hB : ∀ᶠ n in (U : Filter ℕ), (∑ j, ∑ u, tensorWordMass ternaryNoiseWeight u * ‖f n j u‖^2) ≤ B) :
    ∃ A : FeatureModes U N μ J (SpectralIndex N),
      ∀ n j x, A.eval n x j = ternaryDegreeProject D (f n j) (fun i => r j (x i)) := by
  let emb (n : ℕ) : (Fin (N n) → Fin 3) ↪ SpectralIndex N :=
    ⟨fun a => ⟨n,a⟩,fun _ _ h => eq_of_heq (Sigma.mk.inj h).2⟩
  let pull (n : ℕ) := Function.invFun (emb n)
  have hp (n : ℕ) (k : Fin (N n) → Fin 3) : pull n (emb n k) = k :=
    Function.leftInverse_invFun (emb n).injective k
  let M (n : ℕ) (_ : J) : Finset (SpectralIndex N) :=
    (Finset.univ.filter (fun k : Fin (N n) → Fin 3 => ternaryWordDegree k ≤ D)).map (emb n)
  let V (n : ℕ) (j : J) (b : SpectralIndex N) (x : Fin (N n) → X) : ℂ :=
    complexTernaryCoeff (f n j) (pull n b) *
      complexTernaryMode (pull n b) (fun i => r j (x i))
  let S (n : ℕ) (_ : J) (b : SpectralIndex N) : Finset (Fin (N n)) :=
    Finset.univ.filter fun i => pull n b i ≠ 0
  have hev (n : ℕ) (j : J) (x : Fin (N n) → X) :
      (∑ b ∈ M n j, V n j b x) = ternaryDegreeProject D (f n j) (fun i => r j (x i)) := by
    unfold M
    rw [Finset.sum_map]
    simp only [V,hp,ternaryDegreeProject]
  have hOrth (n : ℕ) (j : J) (a : SpectralIndex N) (ha : a ∈ M n j)
      (b : SpectralIndex N) (hb : b ∈ M n j) (hne : a ≠ b) :
      ∑ x : Fin (N n) → X, (coordinateProductWeight (fun _ d => μ.real {d}) x : ℂ) *
        (V n j a x * star (V n j b x)) = 0 := by
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hb
    simp only [V,hp]
    exact pulled_normalized_modes_orthogonal μ (r j) (hr j) _ _ _ (fun h => hne (congrArg (emb n) h))
  have hDep (n : ℕ) (j : J) (b : SpectralIndex N) (_ : b ∈ M n j)
      (x y : Fin (N n) → X) (ha : ∀ i ∈ S n j b, x i = y i) :
      V n j b x = V n j b y := by
    unfold V
    rw [complexTernaryMode_support _ _ _ (fun i hi => congrArg (r j) (ha i hi))]
  have hd (n : ℕ) (j : J) (b : SpectralIndex N) (hb : b ∈ M n j) :
      (S n j b).card ≤ D := by
    obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hb
    simpa only [S,hp,ternaryWordDegree] using (Finset.mem_filter.mp hk).2
  have hInfluence : ∀ᶠ n in (U : Filter ℕ), (∑ i, mixedCoordinateInfluence
      (fun _ d => μ.real {d}) (M n) (V n) (S n) i) ≤ (D : ℝ)*B := by
    filter_upwards [hB] with n hn
    refine (mixed_coordinate_influence_budget (fun _ d => μ.real {d}) (M n) (V n) (S n) D
      (fun _ _ => measureReal_nonneg) (hd n)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    refine (Finset.sum_le_sum (fun j _ => ?_)).trans hn
    rw [← weighted_sq_norm_sum_orthogonal Finset.univ (M n j) _ (V n j) (hOrth n j)]
    simp_rw [hev]
    rw [weighted_role_pullback μ (r j) (hr j) (fun u => ‖ternaryDegreeProject D (f n j) u‖^2)]
    exact ternaryDegreeProject_energy_le D (f n j)
  exact ⟨⟨M,V,S,hOrth,hDep,(D : ℝ)*B,hInfluence⟩,hev⟩

#print axioms exists_ternary_projection_featureModes
#print axioms pulled_normalized_modes_orthogonal
end Green17.PhaseHaar
