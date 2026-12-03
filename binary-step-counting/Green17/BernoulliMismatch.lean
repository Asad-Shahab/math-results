module
public import Green17.ReverseSubsampleVariance
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Exact independent Bernoulli covariance and quantitative
reverse-subsampling of bounded nonnegative mismatch weights. -/
public section
open scoped BigOperators
namespace Green17
open Classical

@[expose] def realBit (b : Bool) : ℝ := if b then 1 else 0

@[expose] noncomputable def bernoulliBitMass (p : ℝ) (b : Bool) : ℝ :=
  if b then p else 1-p

@[expose] noncomputable def bernoulliWordMass {I : Type*} [Fintype I]
    (p : ℝ) (b : I → Bool) : ℝ := ∏ i, bernoulliBitMass p (b i)

theorem bernoulliWordMass_total {I : Type*} [Fintype I] [DecidableEq I] (p : ℝ) :
    (∑ x : I → Bool, bernoulliWordMass p x) = 1 := by
  unfold bernoulliWordMass
  rw [← Fintype.prod_sum]
  have h : ∑ x : Bool, bernoulliBitMass p x = 1 := by simp [bernoulliBitMass]
  simp only [h,Finset.prod_const_one]

theorem bernoulli_centered_covariance {I : Type*} [Fintype I] [DecidableEq I]
    (p : ℝ) (i j : I) :
    (∑ x : I → Bool, bernoulliWordMass p x * ((realBit (x i)-p)*(realBit (x j)-p))) =
      if i=j then p*(1-p) else 0 := by
  let R (a k : I) (b : Bool) := if k=a then realBit b-p else 1
  let F (k : I) (b : Bool) := bernoulliBitMass p b*R i k b*R j k b
  have hR (a : I) (x : I → Bool) : (∏ k, R a k (x k)) = realBit (x a)-p := by
    simp [R,Finset.prod_ite_eq']
  have hsum :
      (∑ x : I → Bool, bernoulliWordMass p x*((realBit (x i)-p)*(realBit (x j)-p))) =
        ∏ k, ∑ b : Bool, F k b := by
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [← hR i x, ← hR j x]
    simp only [F,bernoulliWordMass,Finset.prod_mul_distrib]
    ring
  rw [hsum]
  by_cases h : i=j
  · subst j
    rw [ite_eq_left rfl]
    have H (k : I) : (∑ b : Bool, F k b) = if k=i then p*(1-p) else 1 := by
      by_cases hi : k=i
      · subst k
        simp [F,R,realBit,bernoulliBitMass]
        ring
      · simp [F,R,hi,bernoulliBitMass]
    simp only [H]; simp
  · rw [ite_eq_right h]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [F,R,h,realBit,bernoulliBitMass]
    ring

theorem bernoulli_reverse_subsample {I : Type*} [Fintype I] [DecidableEq I]
    (p M T : ℝ) (hp : 0 < p) (hp₁ : p ≤ 1) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ M) :
    (∑ i, w i)*(∑ b : I → Bool,
      if (∑ i, w i*realBit (b i)) ≤ T then bernoulliWordMass p b else 0) ≤ 2*T/p+4*M/p := by
  apply reverse_subsample_event_mass_le (bernoulliWordMass p) (fun b => ∑ i, w i*realBit (b i))
    p (∑ i, w i) M T hp (Finset.sum_nonneg fun i _ => (hw i).1) hM hT
  · intro b
    apply Finset.prod_nonneg
    intro i _
    unfold bernoulliBitMass
    split
    · exact hp.le
    · exact sub_nonneg.mpr hp₁
  · exact bernoulliWordMass_total p
  · rw [weighted_subsample_variance _ _ _ _ (bernoulli_centered_covariance p)]
    have H : (∑ i, w i^2) ≤ M*∑ i, w i := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      simpa [pow_two] using mul_le_mul_of_nonneg_right (hw i).2 (hw i).1
    calc
      _ ≤ p*(1-p)*(M*∑ i, w i) :=
        mul_le_mul_of_nonneg_left H (mul_nonneg hp.le (sub_nonneg.mpr hp₁))
      _ = (p*M*∑ i, w i)*(1-p) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity [Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => (hw i).1)]) (by linarith)

end Green17
#print axioms Green17.bernoulli_centered_covariance
#print axioms Green17.bernoulli_reverse_subsample
