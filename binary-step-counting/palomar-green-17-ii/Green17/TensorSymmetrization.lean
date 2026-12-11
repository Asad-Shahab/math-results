module
public import Green17.OrderedWickLimit
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

public section
open scoped BigOperators
namespace Green17.SymmetricChaos
open HermiteProduct
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}

@[expose] noncomputable def symmetrize (A : (Fin d → ι) → ℝ) (u : Fin d → ι) : ℝ :=
  (d.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin d), A (u ∘ σ)

omit [Fintype ι] [DecidableEq ι] in
theorem symmetric_symmetrize (A : (Fin d → ι) → ℝ) : Symmetric (symmetrize A) := by
  intro u τ
  unfold symmetrize
  congr 1
  apply Fintype.sum_equiv (Equiv.mulLeft τ)
  intro σ
  rfl

@[expose] def wordPerm (σ : Equiv.Perm (Fin d)) : (Fin d → ι) ≃ (Fin d → ι) where
  toFun u := u ∘ σ
  invFun u := u ∘ σ.symm
  left_inv u := by funext i; simp
  right_inv u := by funext i; simp

omit [DecidableEq ι] in
theorem sum_wordPerm {M : Type*} [AddCommMonoid M]
    (f : (Fin d → ι) → M) (σ : Equiv.Perm (Fin d)) :
    (∑ u, f (u ∘ σ)) = ∑ u, f u :=
  Fintype.sum_equiv (wordPerm σ) _ _ (fun _ => rfl)

theorem chaos_symmetrize (A : (Fin d → ι) → ℝ) (x : ι → ℝ) :
    chaos (symmetrize A) x = chaos A x := by
  have hn : (d.factorial : ℝ) ≠ 0 := by positivity
  unfold chaos
  calc
    _ = (d.factorial : ℝ)⁻¹ * ∑ u : Fin d → ι, ∑ σ : Equiv.Perm (Fin d),
        A (u ∘ σ) * raw (multiplicity (u ∘ σ)) x := by
      simp only [symmetrize, Finset.sum_mul, Finset.mul_sum, multiplicity_comp]
      refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun σ _ => ?_))
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      have h (σ : Equiv.Perm (Fin d)) :
          (∑ u : Fin d → ι, A (u ∘ σ) * raw (multiplicity (u ∘ σ)) x) =
          ∑ u : Fin d → ι, A u * raw (multiplicity u) x :=
        sum_wordPerm (fun u => A u * raw (multiplicity u) x) σ
      simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hn]

theorem chaosL2_symmetrize (A : (Fin d → ι) → ℝ) :
    chaosL2 (symmetrize A) = chaosL2 A := by
  apply MeasureTheory.Lp.ext
  unfold chaosL2
  filter_upwards [(memLp_chaos A).coeFn_toLp,(memLp_chaos (symmetrize A)).coeFn_toLp] with x hA hs
  rw [hA, hs, chaos_symmetrize]

omit [DecidableEq ι] in
theorem wordNorm_symmetrize_le (A : (Fin d → ι) → ℝ) :
    wordNorm (symmetrize A) ≤ wordNorm A := by
  have hn : 0 < (d.factorial : ℝ) := by positivity
  have hp₁ (u : Fin d → ι) : symmetrize A u ^ 2 ≤
      (d.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin d), A (u ∘ σ) ^ 2 := by
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      (Finset.univ : Finset (Equiv.Perm (Fin d)))
      (r := fun σ => A (u ∘ σ)) (f := fun _ => (1:ℝ)) (g := fun σ => A (u ∘ σ)^2)
      (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _) (fun _ _ => by simp)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at h
    rw [symmetrize,mul_pow]
    refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans ?_
    have he : ((d.factorial : ℝ)⁻¹)^2 * (d.factorial : ℝ) = (d.factorial : ℝ)⁻¹ := by
      field_simp
    rw [← mul_assoc,he]
  have hp : wordNorm (symmetrize A) ^ 2 ≤ wordNorm A ^ 2 := by
    rw [wordNorm_sq, wordNorm_sq]
    calc
      _ ≤ ∑ u : Fin d → ι, (d.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin d), A (u ∘ σ) ^ 2 :=
        Finset.sum_le_sum (fun u _ => hp₁ u)
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        have h (σ : Equiv.Perm (Fin d)) :
            (∑ u : Fin d → ι, A (u ∘ σ)^2) = ∑ u : Fin d → ι, A u^2 :=
          sum_wordPerm (fun u => A u^2) σ
        simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
          Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hn.ne']
  exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Real.sqrt_nonneg _) hp

#print axioms chaosL2_symmetrize
#print axioms wordNorm_symmetrize_le
end Green17.SymmetricChaos
