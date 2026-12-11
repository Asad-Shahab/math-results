module
public import Green17.HeterogeneousDegreeQuartic
public import Mathlib.MeasureTheory.Integral.Pi

public section
open MeasureTheory
open scoped BigOperators
namespace Green17

/-- Expand the ordinary power of a block-multilinear mode polynomial as a sum
over ordered tuples of words; the factors in each summand regroup by block. -/
theorem wordMode_power_expand {ι K : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι] [Fintype K]
    (φ : (i : ι) → K → A i → ℝ) (c : (ι → K) → ℝ) (x : (i : ι) → A i) (p : ℕ) :
    (∑ k, c k * ∏ i, φ i (k i) (x i))^p =
      ∑ w : Fin p → (ι → K), (∏ j, c (w j)) * ∏ i, ∏ j, φ i (w j i) (x i) := by
  classical
  have hh := Fintype.prod_sum (fun (_ : Fin p) (k : ι → K) =>
    c k * ∏ i, φ i (k i) (x i))
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hh
  rw [hh]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.prod_mul_distrib, Finset.prod_comm (s := (Finset.univ : Finset (Fin p)))
    (t := (Finset.univ : Finset ι))]

/-- Exact finite product quadrature for a power of a mode polynomial, given
the matching one-site moments for products of that many mode factors. -/
theorem productMode_integral_eq_weight_sum {K A : Type*} {n p : ℕ} {X : Fin n → Type*}
    [Fintype K] [Fintype A] [∀ i, MeasurableSpace (X i)]
    (μ : (i : Fin n) → Measure (X i)) [∀ i, SigmaFinite (μ i)]
    (u : Fin n → A → ℝ) (ψ : (i : Fin n) → K → X i → ℝ) (φ : Fin n → K → A → ℝ)
    (c : (Fin n → K) → ℝ)
    (hi : ∀ i (w : Fin p → K), Integrable (fun y => ∏ j, ψ i (w j) y) (μ i))
    (hm : ∀ i (w : Fin p → K), (∫ y, ∏ j, ψ i (w j) y ∂μ i) =
      ∑ a, u i a * ∏ j, φ i (w j) a) :
    (∫ x : (i : Fin n) → X i, (∑ k, c k * ∏ i, ψ i (k i) (x i))^p ∂Measure.pi μ) =
      ∑ x : Fin n → A, varyingWordMass u x * (∑ k, c k * ∏ i, φ i (k i) (x i))^p := by
  classical
  simp_rw [wordMode_power_expand]
  rw [integral_finsetSum _ (fun w _ => (Integrable.fintype_prod_dep
    (fun i => hi i (fun j => w j i))).const_mul _)]
  simp only [integral_const_mul]
  calc
    _ = ∑ w : Fin p → (Fin n → K), (∏ j, c (w j)) *
        ∏ i, ∑ a, u i a * ∏ j, φ i (w j i) a := by
      apply Finset.sum_congr rfl
      intro w _
      congr 1
      rw [integral_fintype_prod_eq_prod (fun i y => ∏ j, ψ i (w j i) y)]
      exact Finset.prod_congr rfl (fun i _ => hm i (fun j => w j i))
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro w _
      have hs :
          (∑ x : Fin n → A, varyingWordMass u x * ∏ i, ∏ j, φ i (w j i) (x i)) =
          ∏ i, ∑ a, u i a * ∏ j, φ i (w j i) a := by
        simp only [varyingWordMass, ← Finset.prod_mul_distrib]
        exact (Fintype.prod_sum (fun (i : Fin n) (a : A) => u i a * ∏ j, φ i (w j i) a)).symm
      rw [← hs, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring

#print axioms productMode_integral_eq_weight_sum
end Green17
