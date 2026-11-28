module
public import Green17.FiniteClusterCover
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-! Reverse subsampling bound for the qualitative direct-product test:
a small observed weighted mismatch controls the underlying mismatch
on the same event, by a weighted second moment. -/
public section
open scoped BigOperators
namespace Green17
open Classical

theorem weighted_subsample_variance {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]
    (μ : X → ℝ) (b : I → X → ℝ) (w : I → ℝ) (p : ℝ)
    (hc : ∀ i j, (∑ x, μ x * ((b i x-p)*(b j x-p))) = if i=j then p*(1-p) else 0) :
    (∑ x, μ x*((∑ i, w i*b i x)-p*(∑ i, w i))^2) =
      p*(1-p)*(∑ i, w i^2) := by
  have hlin (x : X) : (∑ i, w i*b i x)-p*(∑ i, w i) = ∑ i, w i*(b i x-p) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  let H (x : X) (i j : I) := w i*w j*(μ x * ((b i x-p)*(b j x-p)))
  have hterm (x : X) : μ x * ((∑ i, w i*b i x)-p*(∑ i, w i))^2 = ∑ i, ∑ j, H x i j := by
    rw [hlin,pow_two,Finset.sum_mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [H]
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hcomb (i : I) : (∑ x : X, ∑ j : I, H x i j) = p*(1-p)*(w i^2) := by
    rw [Finset.sum_comm]
    have hrow (j : I) : (∑ x : X, H x i j) = w i*w j*(if i=j then p*(1-p) else 0) := by
      rw [← hc i j,Finset.mul_sum]
    simp only [hrow,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    ring
  simp_rw [hcomb,Finset.mul_sum]

theorem reverse_subsample_event_mass_le {X : Type*} [Fintype X]
    (μ Z : X → ℝ) (p S M T : ℝ) (hp : 0 < p) (hS : 0 ≤ S) (hM : 0 ≤ M)
    (hT : 0 ≤ T) (hμ : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1)
    (hvar : ∑ x, μ x*(Z x-p*S)^2 ≤ p*M*S) :
    S * (∑ x, if Z x ≤ T then μ x else 0) ≤ 2*T/p+4*M/p := by
  let a := ∑ x, if Z x ≤ T then μ x else 0
  have ha₀ : 0 ≤ a := Finset.sum_nonneg fun x _ => by split <;> simp [hμ]
  have ha₁ : a ≤ 1 := by
    rw [← hμ1]
    apply Finset.sum_le_sum
    intro x _
    split <;> simp [hμ]
  by_cases hs : S ≤ 2*T/p
  · exact ((mul_le_of_le_one_right hS ha₁).trans hs).trans
      (le_add_of_nonneg_right (by positivity))
  · have hs' : 2*T < S*p := (div_lt_iff₀ hp).mp (lt_of_not_ge hs)
    have hS₀ : 0 < S := lt_of_le_of_ne hS (by intro h; rw [← h,zero_mul] at hs'; linarith)
    have hh : a*(p*S/2)^2 ≤ ∑ x, μ x*(Z x-p*S)^2 := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : Z x ≤ T
      · simp only [hx,ite_true]
        have hδ : p*S/2 ≤ p*S-Z x := by linarith
        have hpS : 0 ≤ p*S/2 := by positivity
        have H := pow_le_pow_left₀ hpS hδ 2
        have H' : (p*S/2)^2 ≤ (Z x-p*S)^2 := by nlinarith only [H]
        exact mul_le_mul_of_nonneg_left H' (hμ x)
      · simp only [hx,ite_false,zero_mul]
        exact mul_nonneg (hμ x) (sq_nonneg _)
    have ht := hh.trans hvar
    have hpS : 0 < p*S := mul_pos hp hS₀
    have H : (S*a)*p ≤ 4*M := by
      apply le_of_mul_le_mul_right _ hpS
      nlinarith only [ht]
    have H' : S*a ≤ 4*M/p := (le_div_iff₀ hp).mpr H
    exact H'.trans (le_add_of_nonneg_left (by positivity))

end Green17
#print axioms Green17.weighted_subsample_variance
#print axioms Green17.reverse_subsample_event_mass_le
