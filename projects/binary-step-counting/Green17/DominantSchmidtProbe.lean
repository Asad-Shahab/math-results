module
public import Green17.LowResidualRightProbe

/-! The dominant coefficient case gives exact single-component transport
on whichever coordinate block exhibits the improvement. -/
public section
open scoped BigOperators
namespace Green17

theorem dominant_schmidt_probe {I J S K : Type*}
    [Fintype I] [Fintype J] [Fintype S] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (w : I ⊕ J → S → ℝ) (f : (I ⊕ J → S) → ℂ)
    (a : K → (I → S) → ℂ) (b : K → (J → S) → ℂ) (c : K → ℝ)
    (hw : ∀ i x, 0 ≤ w i x)
    (ha : ∀ i j, finiteWeightedInner (fun x : I → S => ∏ k, w (Sum.inl k) (x k)) (a i) (a j) =
      if i = j then 1 else 0)
    (hb : ∀ i j, finiteWeightedInner (fun y : J → S => ∏ k, w (Sum.inr k) (y k)) (b i) (b j) =
      if i = j then 1 else 0)
    (hf : ∀ x y, f (Sum.elim x y) = ∑ i, (c i : ℂ) * (a i x*b i y))
    (hcs : ∑ i, c i^2 ≤ 1) (j : K) (hc : 0 < c j)
    (ρ : ℝ) (hρ : 0 < ρ) (hq : ρ^4 ≤ wordSwapEnergy w f f)
    (hq₁ : wordSwapEnergy w f f ≤ 981/1000) (hdom : 1-(ρ/1000)^2 ≤ c j^2) :
    let u (i : I) := w (Sum.inl i)
    let v (i : J) := w (Sum.inr i)
    wordL2Energy u (a j) = 1 ∧ wordL2Energy v (b j) = 1 ∧
    (((1001:ℝ)/1000*wordSwapEnergy w f f ≤ wordSwapEnergy u (a j) (a j) ∧
        ∀ x, finiteWeightedInner (fun y : J → S => ∏ i, v i (y i))
           (fun y => f (Sum.elim x y)) (b j) = (c j : ℂ)*a j x) ∨
      ((1001:ℝ)/1000*wordSwapEnergy w f f ≤ wordSwapEnergy v (b j) (b j) ∧
        ∀ y, finiteWeightedInner (fun x : I → S => ∏ i, u i (x i))
           (fun x => f (Sum.elim x y)) (a j) = (c j : ℂ)*b j y)) := by
  dsimp only
  let u (x : I → S) := ∏ i, w (Sum.inl i) (x i)
  let v (y : J → S) := ∏ i, w (Sum.inr i) (y i)
  let F (x : I → S) (y : J → S) := f (Sum.elim x y)
  have herr := rect_schmidt_peel_energy u v F a b c ha hb hf j
  have hL : wordL2Energy w (f-(c j:ℂ) • splitProductTest (a j) (b j)) =
      (∑ i, c i^2)-c j^2 := by
    rw [wordL2Energy_split]
    simpa only [u,v,F,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,splitProductTest,
      Sum.elim_inl,Sum.elim_inr] using herr
  have hρ' : ρ ≤ wordSwapFourthNorm w f := by
    apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (wordSwapFourthNorm_nonneg w f)
    rwa [wordSwapFourthNorm_pow_four _ _ hw]
  have hD : wordL2Energy w (f-(c j:ℂ) • splitProductTest (a j) (b j)) ≤
      (wordSwapFourthNorm w f/1000)^2 := by
    rw [hL]
    refine (show (∑ i, c i^2)-c j^2 ≤ (ρ/1000)^2 by linarith).trans ?_
    exact pow_le_pow_left₀ (div_nonneg hρ.le (by norm_num))
      (div_le_div_of_nonneg_right hρ' (by norm_num)) 2
  have hcs' : c j^2 ≤ 1 :=
    (Finset.single_le_sum (fun i _ => sq_nonneg (c i)) (Finset.mem_univ j)).trans hcs
  have hq' : 0 < wordSwapEnergy w f f := (pow_pos hρ 4).trans_le hq
  have ⟨hA,hB,hcol⟩ := normalized_schmidt_diagonal_probe u (fun i => w (Sum.inr i)) F
    a b c ha hb hf j
  refine ⟨hA,hB,?_⟩
  rcases dominant_rank_component_swap_gain w f (a j) (b j) (c j) hw hcs' hq' hq₁ hD with h | h
  · exact Or.inl ⟨h,schmidt_exact_row_component v F a b c hb hf j⟩
  · exact Or.inr ⟨h,hcol⟩

end Green17
#print axioms Green17.dominant_schmidt_probe
