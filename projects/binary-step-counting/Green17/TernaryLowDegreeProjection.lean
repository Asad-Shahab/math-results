module
public import Green17.TernaryGlobalInverse
public import Green17.WeightedOrthogonality

/-! Turn spectral mass into an actual normalized low-degree test. -/
public section
open scoped BigOperators
namespace Green17
open Classical PhaseModulatedStability

@[expose] noncomputable def complexTernaryMode {n : ℕ} (k x : Fin n → Fin 3) : ℂ :=
  (ternaryWordScore k x : ℂ)

@[expose] noncomputable def complexTernaryCoeff {n : ℕ} (f : (Fin n → Fin 3) → ℂ)
    (k : Fin n → Fin 3) : ℂ :=
  finiteWeightedInner (tensorWordMass ternaryNoiseWeight) f (complexTernaryMode k)

@[expose] noncomputable def ternaryDegreeProject {n : ℕ}
    (D : ℕ) (f : (Fin n → Fin 3) → ℂ) (x : Fin n → Fin 3) : ℂ :=
  ∑ k ∈ Finset.univ.filter (fun k => ternaryWordDegree k ≤ D),
    complexTernaryCoeff f k * complexTernaryMode k x

theorem complexTernaryMode_orthogonal {n : ℕ} (k l : Fin n → Fin 3) :
    finiteWeightedInner (tensorWordMass ternaryNoiseWeight) (complexTernaryMode k) (complexTernaryMode l) =
      if k = l then 1 else 0 := by
  have h := congrArg (fun x : ℝ => (x : ℂ)) (ternaryWordScore_orthogonal k l)
  simpa [finiteWeightedInner,complexTernaryMode,Complex.ofReal_sum,Complex.ofReal_mul,apply_ite] using h

theorem complexTernaryCoeff_norm_sq {n : ℕ} (f : (Fin n → Fin 3) → ℂ) (k : Fin n → Fin 3) :
    ‖complexTernaryCoeff f k‖^2 = ternaryComplexCoefficientEnergy f k := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  have hr : (complexTernaryCoeff f k).re = ternaryWordCoeff (fun x => (f x).re) k := by
    unfold complexTernaryCoeff finiteWeightedInner ternaryWordCoeff
    simp only [Complex.re_sum,Complex.re_ofReal_mul,complexTernaryMode]
    apply Finset.sum_congr rfl
    intro x _
    rw [show star (ternaryWordScore k x : ℂ) = (ternaryWordScore k x : ℂ) from Complex.conj_ofReal _]
    simp [Complex.mul_re,mul_assoc]
  have hi : (complexTernaryCoeff f k).im = ternaryWordCoeff (fun x => (f x).im) k := by
    unfold complexTernaryCoeff finiteWeightedInner ternaryWordCoeff
    simp only [Complex.im_sum,Complex.im_ofReal_mul,complexTernaryMode]
    apply Finset.sum_congr rfl
    intro x _
    rw [show star (ternaryWordScore k x : ℂ) = (ternaryWordScore k x : ℂ) from Complex.conj_ofReal _]
    simp [Complex.mul_im,mul_assoc]
  rw [hr,hi]
  unfold ternaryComplexCoefficientEnergy
  ring

theorem finiteWeightedInner_sum_right_set {X K : Type*} [Fintype X]
    (w : X → ℝ) (f : X → ℂ) (u : K → ℂ) (v : K → X → ℂ) (s : Finset K) :
    finiteWeightedInner w f (fun x => ∑ k ∈ s, u k * v k x) =
      ∑ k ∈ s, star (u k) * finiteWeightedInner w f (v k) := by
  unfold finiteWeightedInner
  simp only [star_sum,star_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem finiteWeightedInner_sum_left_set {X K : Type*} [Fintype X]
    (w : X → ℝ) (f : X → ℂ) (u : K → ℂ) (v : K → X → ℂ) (s : Finset K) :
    finiteWeightedInner w (fun x => ∑ k ∈ s, u k * v k x) f =
      ∑ k ∈ s, u k * finiteWeightedInner w (v k) f := by
  unfold finiteWeightedInner
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem ternaryProject_pairing {n : ℕ} (D : ℕ) (f : (Fin n → Fin 3) → ℂ) :
    finiteWeightedInner (tensorWordMass ternaryNoiseWeight) f (ternaryDegreeProject D f) =
      ((∑ k ∈ Finset.univ.filter (fun k => ternaryWordDegree k ≤ D),
        ternaryComplexCoefficientEnergy f k : ℝ) : ℂ) := by
  unfold ternaryDegreeProject
  rw [finiteWeightedInner_sum_right_set,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro k _
  change star (complexTernaryCoeff f k) * complexTernaryCoeff f k = _
  rw [← complexTernaryCoeff_norm_sq,Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
  rfl

theorem ternaryProject_inner_mode {n : ℕ} (D : ℕ) (f : (Fin n → Fin 3) → ℂ)
    (k : Fin n → Fin 3) :
    finiteWeightedInner (tensorWordMass ternaryNoiseWeight) (ternaryDegreeProject D f) (complexTernaryMode k) =
      if ternaryWordDegree k ≤ D then complexTernaryCoeff f k else 0 := by
  unfold ternaryDegreeProject
  rw [finiteWeightedInner_sum_left_set]
  simp only [complexTernaryMode_orthogonal,mul_ite,mul_zero,mul_one,Finset.sum_ite_eq',Finset.mem_filter,
    Finset.mem_univ,true_and]

theorem ternaryProject_norm {n : ℕ} (D : ℕ) (f : (Fin n → Fin 3) → ℂ) :
    (∑ x, tensorWordMass ternaryNoiseWeight x * ‖ternaryDegreeProject D f x‖^2) =
      (∑ k ∈ Finset.univ.filter (fun k => ternaryWordDegree k ≤ D), ternaryComplexCoefficientEnergy f k) := by
  apply Complex.ofReal_injective
  rw [← finiteWeightedInner_self]
  conv_lhs => arg 3; unfold ternaryDegreeProject
  rw [finiteWeightedInner_sum_right_set,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [ternaryProject_inner_mode,ite_eq_left (Finset.mem_filter.mp hk).2,
    ← complexTernaryCoeff_norm_sq,Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
  rfl

theorem modulated_inner_eq_product {n : ℕ} (f L : (Fin n → Fin 3) → ℂ) (P : Fin n → Fin 3 → ℂ) :
    finiteWeightedInner (tensorWordMass ternaryNoiseWeight) (modulate f P) L =
      finiteWeightedInner (tensorWordMass ternaryNoiseWeight) f (fun x => L x * wordProductTest P x) := by
  unfold finiteWeightedInner modulate
  apply Finset.sum_congr rfl
  intro x _
  rw [star_mul]
  ring

theorem ternaryProject_norm_le_one {n : ℕ} (D : ℕ) (f : (Fin n → Fin 3) → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∑ x, tensorWordMass ternaryNoiseWeight x * ‖ternaryDegreeProject D f x‖^2 ≤ 1 := by
  rw [ternaryProject_norm]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_).trans ?_
  · intro k _ _
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  · rw [ternaryComplexEnergy_parseval]
    have hw : ∑ x : Fin n → Fin 3, tensorWordMass ternaryNoiseWeight x = 1 := by
      unfold tensorWordMass
      rw [← Fintype.prod_sum]
      have h : ∑ x : Fin 3, ternaryNoiseWeight x = 1 := by norm_num [ternaryNoiseWeight]
      simp [h]
    rw [← hw]
    exact Finset.sum_le_sum fun x _ => mul_le_of_le_one_right
      (Finset.prod_nonneg (fun i _ => by norm_num [ternaryNoiseWeight]))
      (pow_le_one₀ (norm_nonneg _) (hf x))

/-- Standard correlation form of the qualitative global inverse. The low
degree factor need not be pointwise bounded, but its marginal L² norm is ≤1. -/
theorem ternary_global_inverse_product_correlation (ε : ℝ) (hε : 0 < ε) :
    ∃ D : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ (n : ℕ) (f g h : (Fin n → Fin 3) → ℂ),
        (∀ x, ‖f x‖ ≤ 1) → (∀ x, ‖g x‖ ≤ 1) → (∀ x, ‖h x‖ ≤ 1) →
        ε ≤ ‖tensorCorr ternaryBaseMass g f h‖ →
        ∃ P : UnitPhaseWord (Fin n) (Fin 3), ∃ L : (Fin n → Fin 3) → ℂ,
          (∀ i, P.val i 0 = 1) ∧
          (∀ k, D < ternaryWordDegree k → complexTernaryCoeff L k = 0) ∧
          (∑ x, tensorWordMass ternaryNoiseWeight x * ‖L x‖^2) ≤ 1 ∧
          δ ≤ ‖finiteWeightedInner (tensorWordMass ternaryNoiseWeight) f
            (fun x => L x * wordProductTest P.val x)‖ := by
  obtain ⟨D,δ,hδ,H⟩ := ternary_correlation_global_low_degree ε hε
  refine ⟨D,δ,hδ,?_⟩
  intro n f g h hf hg hh hcor
  obtain ⟨P,hP,hE⟩ := H n f g h hf hg hh hcor
  let F := modulate f P.val
  let L := ternaryDegreeProject D F
  refine ⟨P,L,hP,?_,?_,?_⟩
  · intro k hk
    unfold complexTernaryCoeff L
    rw [ternaryProject_inner_mode,ite_eq_right hk.not_ge]
  · exact ternaryProject_norm_le_one D F
      (fun x => (norm_modulate f P.val P.property x).trans_le (hf x))
  · rw [← modulated_inner_eq_product]
    change δ ≤ ‖finiteWeightedInner _ F (ternaryDegreeProject D F)‖
    rw [ternaryProject_pairing,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hδ.le.trans hE)]
    exact hE

#print axioms ternary_global_inverse_product_correlation

#print axioms ternaryProject_pairing
#print axioms ternaryProject_norm
end Green17
