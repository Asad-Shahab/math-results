module
public import Green17.ScalarHybrid
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Complex.RealDeriv

public section
open Set
open scoped BigOperators
namespace Green17

@[expose] noncomputable def oscillatoryTaylor (n : ℕ) (y : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n+1), y^k / (k.factorial : ℂ)

theorem iteratedDeriv_oscillator (c : ℂ) (n : ℕ) :
    iteratedDeriv n (fun x : ℝ => Complex.exp ((x:ℂ)*c)) =
      fun x : ℝ => c^n * Complex.exp ((x:ℂ)*c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    have h₀ : HasDerivAt (fun y : ℝ => (y:ℂ)) (1:ℂ) x := by
      change HasDerivAt Complex.ofRealCLM (1:ℂ) x
      exact Complex.ofRealCLM.hasDerivAt
    have h := ((h₀.mul_const c).cexp).const_mul (c^n)
    rw [h.deriv,pow_succ]
    ring

theorem oscillatoryTaylor_bound_nonneg (n : ℕ) (x : ℝ) (hx : 0 ≤ x)
    (c : ℂ) (hc : c.re = 0) (hn : ‖c‖ = 1) :
    ‖Complex.exp ((x:ℂ)*c) - oscillatoryTaylor n ((x:ℂ)*c)‖ ≤
      x^(n+1)/(n.factorial:ℝ) := by
  let f := fun y : ℝ => Complex.exp ((y:ℂ)*c)
  let S := Icc (0:ℝ) (x+1)
  have hx1 : 0 < x+1 := by linarith
  have hdiff : ContDiff ℝ ⊤ f := by
    change ContDiff ℝ ⊤ (fun y : ℝ => Complex.exp (Complex.ofRealCLM y*c))
    exact (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  have hi (k : ℕ) (y : ℝ) (hy : y ∈ S) :
      iteratedDerivWithin k f S y = c^k * f y := by
    have hd : ContDiff ℝ (k:ℕ) f := hdiff.of_le le_top
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hx1)
      hd.contDiffAt hy]
    exact congrFun (iteratedDeriv_oscillator c k) y
  have hb (y : ℝ) (hy : y ∈ S) : ‖iteratedDerivWithin (n+1) f S y‖ ≤ 1 := by
    rw [hi _ _ hy, norm_mul, norm_pow, hn, one_pow, one_mul]
    dsimp [f]
    rw [Complex.norm_exp]
    simp [Complex.mul_re,hc]
  have hp : taylorWithinEval f n S 0 x = oscillatoryTaylor n ((x:ℂ)*c) := by
    unfold taylorWithinEval taylorWithin oscillatoryTaylor
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [PolynomialModule.comp_eval]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_zero,
      PolynomialModule.eval_single, taylorCoeffWithin]
    rw [hi _ _ (show (0:ℝ) ∈ S from ⟨le_rfl,hx1.le⟩)]
    simp [f,Complex.real_smul,mul_pow,div_eq_mul_inv]
    ring
  have hdn : ContDiff ℝ (n+1:ℕ) f := hdiff.of_le le_top
  have h := taylor_mean_remainder_bound (f := f) (C := 1) hx1.le
    hdn.contDiffOn (show x ∈ S from ⟨hx,by linarith⟩) hb
  change ‖f x - taylorWithinEval f n S 0 x‖ ≤
    1 * (x-0)^(n+1)/(n.factorial:ℝ) at h
  rw [hp,one_mul,sub_zero] at h
  exact h

/-- Taylor error for characteristic tests is integrably controlled by an
ordinary absolute moment, uniformly on the whole real line. -/
theorem oscillatoryTaylor_bound (n : ℕ) (x : ℝ) :
    ‖smoothPhase 1 x - oscillatoryTaylor n ((x:ℂ)*Complex.I)‖ ≤
      |x|^(n+1)/(n.factorial:ℝ) := by
  have hphase : smoothPhase 1 x = Complex.exp ((x:ℂ)*Complex.I) := by
    simp [smoothPhase]
  rw [hphase]
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
    exact oscillatoryTaylor_bound_nonneg n x hx Complex.I (by simp) (by simp)
  · have h := oscillatoryTaylor_bound_nonneg n (-x) (by linarith) (-Complex.I) (by simp) (by simp)
    have hz : ((-x : ℝ):ℂ) * (-Complex.I) = (x:ℂ)*Complex.I := by
      simp
    rw [hz] at h
    simpa only [abs_of_neg (lt_of_not_ge hx)] using h

#print axioms oscillatoryTaylor_bound
end Green17
