module
public import Green17.GaussianHashFar
public import Green17.GaussianHashNear
public import Green17.HashBucketPartition
public import Green17.HashCollisionIntegration

/-! Dimension-independent near-pair transfer by random scalar Gaussian hashing.
The only discrete input is a bucketwise small-set estimate with a sufficiently
small linear error. -/
public section
open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
namespace Green17
namespace GaussianHash
open Classical

theorem near_pairs_of_noisy_pairs_of_bucket_bound
    (D C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ {X E : Type} [Fintype X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
        (f : X → E) (μ : X → ℝ) (ν : X × X → ℝ) (r : ℝ),
        (∀ x, 0 ≤ μ x) → (∑ x, μ x ≤ 1) → (∀ x, 0 ≤ ν x) →
        0 ≤ r → r ≤ ε / 16 →
        (∀ A : Finset X, finitePairEventMass ν (fun q => q.1 ∈ A ∧ q.2 ∈ A) ≤
          C * finiteSubsetMass μ A * √(finiteSubsetMass μ A) + r * finiteSubsetMass μ A) →
        ε ≤ finitePairEventMass ν (fun q => ‖f q.1 - f q.2‖ ≤ D) →
        δ ≤ finitePairEventMass (fun q : X × X => μ q.1 * μ q.2)
          (fun q => ‖f q.1 - f q.2‖ ≤ R) := by
  let t := ε / (16 * (C+1))
  have ht : 0 < t := div_pos hε (by positivity)
  let K := C / t^3
  have hK : 0 ≤ K := div_nonneg hC (by positivity)
  let W := 8 * max 1 D
  have hW : 0 < W := mul_pos (by norm_num) (zero_lt_one.trans_le (le_max_left ..))
  let u := ε / (16 * (K+1))
  have hu : 0 < u := div_pos hε (by positivity)
  let R := (2*W)/(√(2*Real.pi)*u)
  have hR : 0 < R := by
    dsimp only [R]
    exact div_pos (by positivity) (by positivity [Real.pi_pos])
  refine ⟨R, hR, u, hu, ?_⟩
  intro X E _ _ _ _ _ _ f μ ν r hμ hμ1 hν hr hrε hlocal hnear
  let P := stdGaussian E
  let qμ (x : X × X) := μ x.1 * μ x.2
  have hqμ (x : X × X) : 0 ≤ qμ x := mul_nonneg (hμ _) (hμ _)
  let fhash (s : Bool) (g : E) (x : X) := ShiftedFloorHash.hash W s ((innerSL ℝ (f x)) g)
  let ev (s : Bool) (x : X × X) : Set E := {g | fhash s g x.1 = fhash s g x.2}
  have hmeas (s : Bool) (x : X × X) : MeasurableSet (ev s x) :=
    measurableSet_projected_collision _ _ W s
  let avg (μ' : X × X → ℝ) (s : Bool) : ℝ := ∑ x, μ' x * P.real (ev s x)
  have heq (s : Bool) (g : E) (m : X × X → ℝ) :
      HashCollisionIntegration.massAt m (ev s) g =
        finitePairEventMass m (fun x => fhash s g x.1 = fhash s g x.2) := by
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : fhash s g x.1 = fhash s g x.2 <;> simp [Set.indicator, ev, hx]
  have hpoint (s : Bool) (g : E) :
      HashCollisionIntegration.massAt ν (ev s) g ≤
        C * √(√(HashCollisionIntegration.massAt qμ (ev s) g)) + r := by
    rw [heq, heq]
    exact HashBucketPartition.collision_bound_of_bucket_bound μ ν (fhash s g) C r hC hr hμ hμ1 hlocal
  have hupper (s : Bool) : avg ν s ≤ C*t+r+K*(avg qμ s) :=
    HashCollisionIntegration.integral_collision_affine P ν qμ (ev s) (hmeas s)
      C r t hC ht hqμ (hpoint s)
  have hnear' (x : X × X) (hx : ‖f x.1 - f x.2‖ ≤ D) :
      (3/4 : ℝ) ≤ P.real (ev false x) + P.real (ev true x) := by
    have hh := stdGaussian_near_collision_sum (f x.1) (f x.2) D hx
    dsimp only at hh
    change ENNReal.ofReal (3/4 : ℝ) ≤ P (ev false x) + P (ev true x) at hh
    have hh' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top P _, measure_ne_top P _⟩) hh
    rw [ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)] at hh'
    exact hh'
  have hfar (s : Bool) (x : X × X) (hx : R ≤ ‖f x.1 - f x.2‖) :
      P.real (ev s x) ≤ u := by
    have hh := stdGaussian_hash_far_collision_le (f x.1) (f x.2) W
      (if s then 1/2 else 0) R hW hR hx
    change P (ev s x) ≤ _ at hh
    have hden : 0 < √(2*Real.pi) := Real.sqrt_pos.2 (by positivity [Real.pi_pos])
    have hval : (2*W)/(√(2*Real.pi)*R) = u := by
      dsimp only [R]
      field_simp [hden.ne', hW.ne', hu.ne']
    rw [hval] at hh
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq (ENNReal.toReal_ofReal hu.le)
  have Hnear : ε * (3/4) ≤ avg ν false + avg ν true := by
    apply (mul_le_mul_of_nonneg_right hnear (by norm_num)).trans
    unfold finitePairEventMass avg
    rw [Finset.sum_add_distrib |>.symm,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro x _
    by_cases hx : ‖f x.1 - f x.2‖ ≤ D
    · simp only [hx, ite_true, ← mul_add]
      exact mul_le_mul_of_nonneg_left (hnear' x hx) (hν x)
    · simp only [hx, ite_false, zero_mul]
      exact add_nonneg (mul_nonneg (hν x) ENNReal.toReal_nonneg)
        (mul_nonneg (hν x) ENNReal.toReal_nonneg)
  let M := finitePairEventMass qμ (fun x => ‖f x.1 - f x.2‖ ≤ R)
  have hqsum : ∑ x, qμ x ≤ 1 := by
    rw [Fintype.sum_prod_type]
    simp only [qμ, ← Finset.mul_sum, ← Finset.sum_mul]
    have h0 : 0 ≤ ∑ x, μ x := Finset.sum_nonneg fun x _ => hμ x
    exact (mul_le_of_le_one_right h0 hμ1).trans hμ1
  have Hfar (s : Bool) : avg qμ s ≤ M+u := by
    calc
      _ ≤ ∑ x, ((if ‖f x.1 - f x.2‖ ≤ R then qμ x else 0) + qμ x * u) := by
        apply Finset.sum_le_sum
        intro x _
        by_cases hx : ‖f x.1 - f x.2‖ ≤ R
        · have hp : P.real (ev s x) ≤ 1 := by
            simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top
              (prob_le_one (μ := P) (s := ev s x))
          exact (mul_le_of_le_one_right (hqμ x) hp).trans (by simpa [hx] using mul_nonneg (hqμ x) hu.le)
        · simp only [hx, ite_false, zero_add]
          exact mul_le_mul_of_nonneg_left (hfar s x (le_of_not_ge hx)) (hqμ x)
      _ ≤ M+u := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        apply add_le_add_right
        exact (mul_le_mul_of_nonneg_right hqsum hu.le).trans_eq (one_mul _)
  have hCt : C*t ≤ ε/16 := by
    dsimp only [t]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 16 * (C + 1))]
    nlinarith
  have hKu : K*u ≤ ε/16 := by
    dsimp only [u]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 16 * (K + 1))]
    nlinarith
  have H (s : Bool) : avg ν s ≤ C*t+r+K*(M+u) :=
    (hupper s).trans (by gcongr; exact Hfar s)
  by_contra! hfail
  change M < u at hfail
  have hmul := mul_le_mul_of_nonneg_left hfail.le hK
  nlinarith [H false,H true]

#print axioms near_pairs_of_noisy_pairs_of_bucket_bound
end GaussianHash
end Green17
