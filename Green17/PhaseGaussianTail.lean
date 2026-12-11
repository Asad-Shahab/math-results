module
public import Green17.PhaseLimitFromMoments
public import Green17.PrimitiveProjectionMoments

public section
open MeasureTheory ProbabilityTheory Filter Matrix
open scoped BigOperators Topology MatrixOrder
namespace Green17

theorem expMoment_taylor_tail {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (g : X → ℝ) (hg : Integrable (fun x => Real.exp (2*|g x|)) μ)
    (hgpow : ∀ k : ℕ, Integrable (fun x => (g x)^k) μ) :
    ∀ ε : ℝ, 0 < ε →
      ∃ n : ℕ, Even (n+1) ∧ (∫ x, (g x)^(n+1) ∂μ)/(n.factorial:ℝ) < ε := by
  intro ε hε
  let M := ∫ x, Real.exp (2*|g x|) ∂μ
  have hp : Tendsto (fun m : ℕ => (1/2:ℝ)^(m+1)*M) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ)<1)
    simpa only [pow_succ, mul_zero, zero_mul] using ((h.mul_const (1/2:ℝ)).mul_const M)
  obtain ⟨m,hm⟩ := ((tendsto_order.mp hp).2 ε hε).exists
  let p := 2*(m+1)
  let n := p-1
  have hpn : n+1=p := by dsimp [n,p]; omega
  have even : Even (n+1) := by rw [hpn]; exact ⟨m+1,two_mul _⟩
  have hs (m : ℕ) : 2*(m+1) ≤ 2^(m+1) := by
    induction m with
    | zero => decide
    | succ m ih => rw [pow_succ]; omega
  have hs' : (p:ℝ) ≤ (2:ℝ)^(m+1) := by exact_mod_cast hs m
  have hcoef : (p:ℝ)*(1/2:ℝ)^p ≤ (1/2:ℝ)^(m+1) := by
    refine (mul_le_mul_of_nonneg_right hs' (by positivity)).trans_eq ?_
    dsimp [p]
    rw [pow_mul, ← mul_pow]
    norm_num
  have hpoint (x : X) : (g x)^(n+1)/(n.factorial:ℝ) ≤
      (1/2:ℝ)^(m+1) * Real.exp (2*|g x|) := by
    have h := Real.pow_div_factorial_le_exp (x := 2*|g x|) (by positivity) p
    rw [mul_pow] at h
    have hfact : (p.factorial:ℝ) = (p:ℝ)*(n.factorial:ℝ) := by
      rw [← hpn, Nat.factorial_succ]
      norm_num
    have he : (g x)^(n+1)/(n.factorial:ℝ) =
        ((p:ℝ)*(1/2:ℝ)^p) * ((2:ℝ)^p * |g x|^p / (p.factorial:ℝ)) := by
      rw [← even.pow_abs, hpn, hfact]
      have hpos : (p:ℝ) ≠ 0 := by dsimp [p]; positivity
      field_simp
      rw [← mul_pow, ← mul_pow]
      congr 1
      ring
    rw [he]
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans
      (mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le)
  refine ⟨n,even,?_⟩
  rw [← integral_div]
  have hh := integral_mono_ae ((hgpow (n+1)).div_const (n.factorial:ℝ))
    (hg.const_mul ((1/2:ℝ)^(m+1))) (Filter.Eventually.of_forall hpoint)
  rw [integral_const_mul] at hh
  exact hh.trans_lt hm

namespace SymmetricChaos
open HermiteProduct

theorem gaussianLinear_exp_abs_integrable {J : Type*} [Fintype J] (v : J → ℝ) :
    Integrable (fun x : J → ℝ => Real.exp (2*|∑ j, v j*x j|)) (std J) := by
  have h (a : ℝ) : Integrable (fun x : J → ℝ => Real.exp (a*∑ j, v j*x j)) (std J) := by
    simp only [Finset.mul_sum, Real.exp_sum, ← mul_assoc]
    exact Integrable.fintype_prod (fun j => integrable_exp_mul_gaussianReal (a*v j))
  have hp := h 2
  have hn := h (-2)
  refine (hp.add hn).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · apply Measurable.aestronglyMeasurable
    fun_prop
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le, Pi.add_apply]
    by_cases hx : 0 ≤ ∑ j, v j*x j
    · rw [abs_of_nonneg hx]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_neg (lt_of_not_ge hx), mul_neg, ← neg_mul]
      exact le_add_of_nonneg_left (Real.exp_pos _).le

#print axioms gaussianLinear_exp_abs_integrable
end SymmetricChaos
#print axioms expMoment_taylor_tail
end Green17
