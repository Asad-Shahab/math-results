module
public import Green17.Gaussian61Scores

public section
open scoped BigOperators
open MeasureTheory
namespace Green17.GaussianCounting
open Green17 PhaseHaar

theorem omega_mul_star : omega * star omega = 1 := by
  have h : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [omega,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im]
  · nlinarith
  · ring

theorem omega_times_omega : omega * omega = star omega := by simpa only [pow_two] using omega_sq

theorem star_omega_times_star_omega : star omega * star omega = omega := by
  have h := congrArg (star : ℂ → ℂ) omega_times_omega
  simpa only [star_mul,star_star] using h

theorem star_omega_times_omega : star omega * omega = 1 :=
  (mul_comm _ _).trans omega_mul_star

private theorem m₁ : omega * (starRingEnd ℂ) omega = 1 := omega_mul_star
private theorem m₂ : (starRingEnd ℂ) omega * omega = 1 := star_omega_times_omega
private theorem m₃ : omega ^ 2 = (starRingEnd ℂ) omega := omega_sq
private theorem m₄ : ((starRingEnd ℂ) omega) ^ 2 = omega := by
  rw [pow_two]
  exact star_omega_times_star_omega
private theorem m₅ : (starRingEnd ℂ) omega * (starRingEnd ℂ) omega = omega := star_omega_times_star_omega
private theorem m₆ : omega * omega = (starRingEnd ℂ) omega := omega_times_omega
private theorem m₇ : (starRingEnd ℂ) omega = -1 - omega := by
  have h := omega_sum_zero
  rw [m₃] at h
  linear_combination h

/-- First conjugate, then direct, yields exactly the two blocks of (18). -/
@[expose] noncomputable def orientedScore (a : Fin 2) (s : Fin 3) : ℂ :=
  if a = 0 then star (cubicScore s) else cubicScore s

@[expose] noncomputable def covarianceBlock (a : Fin 2) (i j : Fin 3) : ℂ :=
  if i = j then 1
  else (1 + (if (j = i+1) ↔ a = 0 then omega else star omega)) / 2

/-- The displayed matrices in Eq. (18), in the same order as the two
complex coordinates presented to each role. -/
theorem covarianceBlock_first :
    covarianceBlock 0 = !![1,(1+omega)/2,(1+star omega)/2;
      (1+star omega)/2,1,(1+omega)/2; (1+omega)/2,(1+star omega)/2,1] := by
  funext i j
  fin_cases i <;> fin_cases j <;> norm_num [covarianceBlock]

theorem covarianceBlock_second :
    covarianceBlock 1 = !![1,(1+star omega)/2,(1+omega)/2;
      (1+omega)/2,1,(1+star omega)/2; (1+star omega)/2,(1+omega)/2,1] := by
  funext i j
  fin_cases i <;> fin_cases j <;> norm_num [covarianceBlock]

theorem cubicScore_zero : cubicScore 0 = 1 := by simp [cubicScore]
theorem cubicScore_one : cubicScore 1 = omega := by simp [cubicScore]
theorem cubicScore_two : cubicScore 2 = star omega := omega_sq

private theorem supportRoleEquiv (t : TernaryAtom) (j : Fin 3) :
    (ternaryPhaseSupportEquiv t).val j = ternaryRole j t := rfl

private theorem supportAverage (f : ternaryPhaseSupport → ℂ) :
    (∑ p : ternaryPhaseSupport, ((ternaryPhaseProbability : Measure ternaryPhaseSupport).real {p} : ℂ) *
      f p) = ∑ t : TernaryAtom, (1/6 : ℂ) * f (ternaryPhaseSupportEquiv t) := by
  symm
  apply Fintype.sum_equiv ternaryPhaseSupportEquiv
  intro t
  rw [ternaryPhaseProbability_atom]
  norm_num

set_option maxHeartbeats 1500000 in
theorem orientedScore_covariance (a : Fin 2) (i j : Fin 3) :
    (∑ p : ternaryPhaseSupport, ((ternaryPhaseProbability : Measure ternaryPhaseSupport).real {p} : ℂ) *
      (orientedScore a (p.val i) * star (orientedScore a (p.val j)))) = covarianceBlock a i j := by
  rw [supportAverage]
  simp only [supportRoleEquiv]
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_three,orientedScore,ternaryRole,
      covarianceBlock,cubicScore_zero,cubicScore_one,cubicScore_two,m₁,m₂,m₃,m₄,m₅,m₆] <;>
    ring_nf <;> simp [m₁,m₂,m₃,m₄,m₅,m₆] <;> ring

set_option maxHeartbeats 1500000 in
theorem orientedScore_pseudo (a : Fin 2) (i j : Fin 3) :
    (∑ p : ternaryPhaseSupport, ((ternaryPhaseProbability : Measure ternaryPhaseSupport).real {p} : ℂ) *
      (orientedScore a (p.val i) * orientedScore a (p.val j))) = 0 := by
  rw [supportAverage]
  simp only [supportRoleEquiv]
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_three,orientedScore,ternaryRole,
      cubicScore_zero,cubicScore_one,cubicScore_two,m₁,m₂,m₃,m₄,m₅,m₆] <;>
    simp only [m₁,m₂,m₃,m₄,m₅,m₆,m₇] <;> ring

theorem orientedScore_mean (a : Fin 2) (j : Fin 3) :
    (∑ p : ternaryPhaseSupport, ((ternaryPhaseProbability : Measure ternaryPhaseSupport).real {p} : ℂ) *
      orientedScore a (p.val j)) = 0 := by
  rw [supportAverage]
  simp only [supportRoleEquiv]
  fin_cases a <;> fin_cases j <;>
    norm_num [Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_three,orientedScore,ternaryRole,
      cubicScore_zero,cubicScore_one,cubicScore_two] <;> simp only [m₇] <;> ring

#print axioms orientedScore_covariance
#print axioms orientedScore_pseudo
end Green17.GaussianCounting
