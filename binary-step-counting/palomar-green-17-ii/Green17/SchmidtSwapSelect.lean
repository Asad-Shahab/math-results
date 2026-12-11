module
public import Green17.SchmidtSwapKernel
public import Green17.SchmidtSwapArithmetic

/-! Pick a leading Schmidt coefficient in the high-swap regime. -/
public section
open scoped BigOperators
namespace Green17

theorem schmidt_select_for_near_unit_swap {I J S K : Type*} [Fintype I] [Fintype J]
    [Fintype S] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K] [Subsingleton I]
    (w : I ⊕ J → S → ℝ) (f : (I ⊕ J → S) → ℂ)
    (a : K → (I → S) → ℂ) (b : K → (J → S) → ℂ) (lam : K → ℝ)
    (hw : ∀ i x, 0 ≤ w i x)
    (ha : ∀ i j, finiteWeightedInner (fun x : I → S => ∏ k, w (Sum.inl k) (x k)) (a i) (a j) =
      if i = j then 1 else 0)
    (hb : ∀ i j, finiteWeightedInner (fun y : J → S => ∏ k, w (Sum.inr k) (y k)) (b i) (b j) =
      if i = j then 1 else 0)
    (hf : ∀ z, f z =
      ∑ k, (lam k : ℂ) * a k (fun i => z (Sum.inl i)) * b k (fun j => z (Sum.inr j)))
    (hn : ∑ k, lam k ^ 2 = 1) (hnear : (19:ℝ)/20 ≤ wordSwapEnergy w f f) :
    ∃ j, 1 - 2*(1 - wordSwapEnergy w f f) ≤ lam j ^ 2 ∧ lam j ^ 2 ≤ 1 ∧
      wordSwapEnergy w f f + (1-lam j^2)/2 ≤
        wordSwapEnergy (fun k => w (Sum.inr k)) (b j) (b j) := by
  let P (j : K) := lam j ^ 2
  let E (j k : K) := wordSwapEnergy (fun i => w (Sum.inr i)) (b j) (b k)
  let q := wordSwapEnergy w f f
  have hdec : q = ∑ j, ∑ k, P j * P k * E j k := wordSwapEnergy_schmidt w f a b lam ha hf
  have hnorm (j : K) : (∑ y : J → S, (∏ k, w (Sum.inr k) (y k)) * ‖b j y‖ ^ 2) = 1 := by
    have h := hb j j
    simp only [ite_true, finiteWeightedInner_self] at h
    exact_mod_cast h
  have hE (j k : K) : E j k ≤ 1 := by
    unfold E
    refine (wordSwapEnergy_le_norm_products _ _ _ (fun i x => hw (Sum.inr i) x)).trans_eq ?_
    rw [hnorm, hnorm, mul_one]
  have ho (j k : K) (hjk : j ≠ k) : E j k ≤ 1/2 := by
    apply wordSwapEnergy_orthogonal_le_half _ _ _ (fun i x => hw (Sum.inr i) x) (hnorm j) (hnorm k)
    simpa [hjk] using hb j k
  have : Nonempty K := by
    rcases isEmpty_or_nonempty K with h | h
    · let _ := h
      simp at hn
    · exact h
  obtain ⟨j,hj⟩ := normalized_swap_spectral_leading_weight P E (1-q)
    (fun k => sq_nonneg (lam k)) hn (fun j => hE j j) ho (by rw [← hdec]; ring_nf; rfl)
  have hP : P j ≤ 1 := by
    rw [← hn]
    exact Finset.single_le_sum (fun k _ => sq_nonneg (lam k)) (Finset.mem_univ j)
  have hHi : (9:ℝ)/10 ≤ P j := by
    change (19:ℝ)/20 ≤ q at hnear
    linarith
  have hGain := spectral_mixture_single_le P E j (fun k => sq_nonneg (lam k)) hn hE ho
  rw [← hdec] at hGain
  exact ⟨j,hj,hP,leading_swap_gain hnear hHi hP hGain⟩

end Green17
