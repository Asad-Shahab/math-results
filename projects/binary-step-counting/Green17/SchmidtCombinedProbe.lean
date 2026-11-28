module
public import Green17.LowResidualSpectrum

/-! A linear combination of left Schmidt factors extracts the matching
combination of right factors, even after fixing any of the right coordinates. -/
public section
open scoped BigOperators
namespace Green17

theorem finiteWeightedInner_sum_right {A K : Type*} [Fintype A] [Fintype K]
    (w : A → ℝ) (f : A → ℂ) (g : K → A → ℂ) (c : K → ℂ) :
    finiteWeightedInner w f (fun x => ∑ k, c k * g k x) =
      ∑ k, star (c k) * finiteWeightedInner w f (g k) := by
  unfold finiteWeightedInner
  simp only [star_sum,star_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- Pointwise extraction is stronger than a statement for just the
unrestricted overlap, so restriction on the right can follow for free. -/
theorem schmidt_combined_column_probe {A B K : Type*} [Fintype A] [Fintype K] [DecidableEq K]
    (u : A → ℝ) (F : A → B → ℂ) (a : K → A → ℂ) (b : K → B → ℂ)
    (c : K → ℝ) (d : K → ℂ)
    (ha : ∀ i j, finiteWeightedInner u (a i) (a j) = if i = j then 1 else 0)
    (hf : ∀ x y, F x y = ∑ i, (c i : ℂ) * (a i x * b i y)) (y : B) :
    finiteWeightedInner u (fun x => F x y) (fun x => ∑ i, d i*a i x) =
      ∑ i, (star (d i)*(c i:ℂ)) * b i y := by
  rw [finiteWeightedInner_sum_right]
  apply Finset.sum_congr rfl
  intro i _
  rw [schmidt_exact_column_component u F a b c ha hf i y]
  ring

/-- Any coordinate-conditioned right test can be paired with the same
left Schmidt probe under any finite weight on residual words. -/
theorem schmidt_combined_restriction_probe {A B K Z : Type*}
    [Fintype A] [Fintype K] [DecidableEq K] [Fintype Z]
    (u : A → ℝ) (v : Z → ℝ) (F : A → B → ℂ) (a : K → A → ℂ) (b : K → B → ℂ)
    (c : K → ℝ) (d : K → ℂ) (κ : Z → B) (P : Z → ℂ)
    (ha : ∀ i j, finiteWeightedInner u (a i) (a j) = if i = j then 1 else 0)
    (hf : ∀ x y, F x y = ∑ i, (c i : ℂ) * (a i x * b i y)) :
    finiteWeightedInner (fun p : A × Z => u p.1 * v p.2)
      (fun p => F p.1 (κ p.2)) (fun p => (∑ i, d i*a i p.1)*P p.2) =
      finiteWeightedInner v (fun z => ∑ i, (star (d i)*(c i:ℂ))*b i (κ z)) P := by
  unfold finiteWeightedInner
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  dsimp only
  rw [← schmidt_combined_column_probe u F a b c d ha hf (κ z)]
  unfold finiteWeightedInner
  conv_rhs => rw [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Complex.ofReal_mul,star_mul]
  ring

end Green17
