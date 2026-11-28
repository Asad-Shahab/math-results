module
public import Green17.GradedChaosClosure

public section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace Green17.SymmetricChaos
open HermiteProduct

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem chaos_sub_arrays {d : ℕ} (A B : (Fin d → ι) → ℝ) (x : ι → ℝ) :
    chaos (A-B) x = chaos A x - chaos B x := by
  simp [chaos, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem chaosL2_sub_arrays {d : ℕ} (A B : (Fin d → ι) → ℝ) :
    chaosL2 (A-B) = chaosL2 A - chaosL2 B := by
  apply Lp.ext
  filter_upwards [chaosL2_coefficients_ae (A-B), chaosL2_coefficients_ae A,
    chaosL2_coefficients_ae B, Lp.coeFn_sub (chaosL2 A) (chaosL2 B)] with x h₀ h₁ h₂ h₃
  rw [h₀, h₃, Pi.sub_apply, h₁, h₂, chaos_sub_arrays]

theorem gradedChaos_sub_arrays {D : ℕ} (A B : (i : Fin D) → (Fin i.val → ι) → ℝ) :
    gradedChaos (fun i => A i - B i) = gradedChaos A - gradedChaos B := by
  simp [gradedChaos, chaosL2_sub_arrays, Finset.sum_sub_distrib]

theorem gradedProduct_sub_left {D E : ℕ}
    {A A' : (i : Fin D) → (Fin i.val → ι) → ℝ}
    {B : (j : Fin E) → (Fin j.val → ι) → ℝ}
    (hA : ∀ i, Symmetric (A i)) (hA' : ∀ i, Symmetric (A' i)) (hB : ∀ j, Symmetric (B j)) :
    gradedProduct A B - gradedProduct A' B = gradedProduct (fun i => A i - A' i) B := by
  have hsub (i : Fin D) : Symmetric (A i - A' i) := by
    intro u σ
    change A i (u ∘ σ) - A' i (u ∘ σ) = A i u - A' i u
    rw [hA i u σ, hA' i u σ]
  apply Lp.ext
  filter_upwards [gradedProduct_ae hA hB, gradedProduct_ae hA' hB,
    gradedProduct_ae hsub hB, Lp.coeFn_sub (gradedProduct A B) (gradedProduct A' B)]
    with x ha ha' hs ht
  rw [ht, Pi.sub_apply, ha, ha', hs]
  simp [chaos_sub_arrays, Finset.sum_sub_distrib, sub_mul]

/-- A vanishing L² error in bounded degree remains negligible when
multiplying by a uniformly bounded fixed-degree chaos sum. -/
theorem tendsto_gradedProduct_sub_left {S : Type*} {l : Filter S} {α : S → Type*}
    [∀ s, Fintype (α s)] [∀ s, DecidableEq (α s)] {D E : ℕ}
    (A A' : (s : S) → (i : Fin D) → (Fin i.val → α s) → ℝ)
    (B : (s : S) → (j : Fin E) → (Fin j.val → α s) → ℝ)
    (hA : ∀ s i, Symmetric (A s i)) (hA' : ∀ s i, Symmetric (A' s i))
    (hB : ∀ s i, Symmetric (B s i))
    (ha : Tendsto (fun s => ‖gradedChaos (A s)-gradedChaos (A' s)‖) l (𝓝 0))
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ᶠ s in l, ‖gradedChaos (B s)‖ ≤ C) :
    Tendsto (fun s => ‖gradedProduct (A s) (B s)-gradedProduct (A' s) (B s)‖) l (𝓝 0) := by
  let K : ℝ := ∑ i : Fin D, ∑ j : Fin E, multiplicationConstant i.val j.val
  have hK : 0 ≤ K := by
    unfold K multiplicationConstant
    positivity
  have ht := (ha.mul_const C).const_mul K
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa only [zero_mul,mul_zero] using ht)
  filter_upwards [hb] with s hs
  rw [gradedProduct_sub_left (hA s) (hA' s) (hB s)]
  have hsub (i : Fin D) : Symmetric (A s i - A' s i) := by
    intro u σ
    change A s i (u ∘ σ) - A' s i (u ∘ σ) = A s i u - A' s i u
    rw [hA s i u σ, hA' s i u σ]
  refine (norm_gradedProduct_le hsub (hB s)).trans ?_
  rw [gradedChaos_sub_arrays]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (norm_nonneg _)) hK

#print axioms tendsto_gradedProduct_sub_left
end Green17.SymmetricChaos
