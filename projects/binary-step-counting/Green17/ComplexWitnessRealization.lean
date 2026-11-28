module
public import Green17.OriginalTernaryTerminalLaw
public import Green17.PhaseProjectionApproximation
public import Green17.CharacteristicWitnessExtraction

public section
open MeasureTheory Filter
open scoped Topology BigOperators
namespace Green17.PhaseHaar
open Green17 SymmetricChaos

/-- The two real coefficient arrays of an exact complex witness. -/
@[expose] noncomputable def complexWitnessRealPart {n : ℕ}
    (f : (Fin n → Fin 3) → ℂ) (b : Bool) (x : Fin n → Fin 3) : ℝ :=
  if b then (f x).im else (f x).re

theorem complexWitnessRealPart_coeff {n : ℕ}
    (f : (Fin n → Fin 3) → ℂ) (b : Bool) (k : Fin n → Fin 3) :
    ternaryWordCoeff (complexWitnessRealPart f b) k =
      complexWitnessRealPart (complexTernaryCoeff f) b k := by
  cases b
  · simp only [complexWitnessRealPart,Bool.false_eq_true,ite_false]
    unfold complexTernaryCoeff finiteWeightedInner ternaryWordCoeff
    simp only [Complex.re_sum,Complex.re_ofReal_mul,complexTernaryMode]
    apply Finset.sum_congr rfl
    intro x _
    rw [show star (ternaryWordScore k x : ℂ) = (ternaryWordScore k x : ℂ) from Complex.conj_ofReal _]
    simp [complexWitnessRealPart,Complex.mul_re,mul_assoc]
  · simp only [complexWitnessRealPart,ite_true]
    unfold complexTernaryCoeff finiteWeightedInner ternaryWordCoeff
    simp only [Complex.im_sum,Complex.im_ofReal_mul,complexTernaryMode]
    apply Finset.sum_congr rfl
    intro x _
    rw [show star (ternaryWordScore k x : ℂ) = (ternaryWordScore k x : ℂ) from Complex.conj_ofReal _]
    simp [complexWitnessRealPart,Complex.mul_im,mul_assoc]

theorem complexWitnessRealPart_degree {n : ℕ} (d : ℕ)
    (f : (Fin n → Fin 3) → ℂ) (b : Bool)
    (h : ∀ k, d < ternaryWordDegree k → complexTernaryCoeff f k = 0)
    (k : Fin n → Fin 3) (hk : d < siteModeDegree k) :
    ternaryWordCoeff (complexWitnessRealPart f b) k = 0 := by
  have hz : complexTernaryCoeff f k = 0 := h k (by
    simpa only [siteModeDegree,ternaryWordDegree,Fintype.card_subtype] using hk)
  rw [complexWitnessRealPart_coeff]
  cases b <;> simp [complexWitnessRealPart,hz]

theorem complexWitnessRealPart_energy {n : ℕ}
    (f : (Fin n → Fin 3) → ℂ) (b : Bool) :
    (∑ k, (ternaryWordCoeff (complexWitnessRealPart f b) k)^2) ≤
      CharacteristicQuantization.energy (tensorWordMass ternaryNoiseWeight) f := by
  rw [← ternaryWordCoeff_parseval,CharacteristicQuantization.energy]
  apply Finset.sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ ((CharacteristicRefinement.ternaryWordMass_mem n).1 x)
  rw [← sq_abs (complexWitnessRealPart f b x)]
  apply pow_le_pow_left₀ (abs_nonneg _)
  cases b
  · simpa [complexWitnessRealPart] using Complex.abs_re_le_norm (f x)
  · simpa [complexWitnessRealPart] using Complex.abs_im_le_norm (f x)

theorem ternaryDegreeProject_high_zero {n : ℕ} (d : ℕ)
    (f : (Fin n → Fin 3) → ℂ) (k : Fin n → Fin 3) (h : d < ternaryWordDegree k) :
    complexTernaryCoeff (ternaryDegreeProject d f) k = 0 := by
  unfold complexTernaryCoeff
  rw [ternaryProject_inner_mode,ite_eq_right (not_le.mpr h)]

theorem ternaryDegreeProject_eq_of_high_zero {n : ℕ} (d : ℕ)
    (f : (Fin n → Fin 3) → ℂ)
    (h : ∀ k, d < ternaryWordDegree k → complexTernaryCoeff f k = 0) :
    ternaryDegreeProject d f = f := by
  funext x
  apply Complex.ext
  · have he : (f x).re = _ := ternaryWordScore_expansion (complexWitnessRealPart f false) x
    rw [he]
    simp only [ternaryDegreeProject,Complex.re_sum,complexTernaryMode,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    rw [complexWitnessRealPart_coeff]
    by_cases hk : ternaryWordDegree k ≤ d
    · simp [complexWitnessRealPart,hk]
    · simp [complexWitnessRealPart,hk,h k (lt_of_not_ge hk)]
  · have he : (f x).im = _ := ternaryWordScore_expansion (complexWitnessRealPart f true) x
    rw [he]
    simp only [ternaryDegreeProject,Complex.im_sum,complexTernaryMode,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    rw [complexWitnessRealPart_coeff]
    by_cases hk : ternaryWordDegree k ≤ d
    · simp [complexWitnessRealPart,hk]
    · simp [complexWitnessRealPart,hk,h k (lt_of_not_ge hk)]

theorem jointHybridPolynomial_allTernary_witness {n : ℕ}
    (f : (Fin n → Fin 3) → ℂ) (b : Bool) (j : Fin 3)
    (x : Fin n → ternaryPhaseSupport) :
    jointHybridPolynomial (fun _ : Fin n => false) j (ternaryWordCoeff (complexWitnessRealPart f b)) x =
      complexWitnessRealPart f b (fun i => (x i).val j) := by
  exact (ternaryWordScore_expansion (complexWitnessRealPart f b) _).symm

#print axioms jointHybridPolynomial_allTernary_witness
#print axioms ternaryDegreeProject_eq_of_high_zero
end Green17.PhaseHaar
