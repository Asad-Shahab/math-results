module
public import Green17.SchmidtProbeSelection

/-! Once the dominant coefficient is excluded, a sufficiently close
retained Schmidt sum produces an improving right block with exact transport. -/
public section
open scoped BigOperators
namespace Green17

theorem low_residual_right_probe {I J S K : Type*}
    [Fintype I] [Fintype J] [Fintype S] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (w : I ⊕ J → S → ℝ) (f F : (I ⊕ J → S) → ℂ)
    (a : K → (I → S) → ℂ) (b : K → (J → S) → ℂ) (c : K → ℝ)
    (T : Finset K) (δ ρ M : ℝ)
    (hw : ∀ i x, 0 ≤ w i x) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hρ : 0 < ρ)
    (hM : 0 ≤ M)
    (ha : ∀ i j, finiteWeightedInner (fun x : I → S => ∏ k, w (Sum.inl k) (x k)) (a i) (a j) =
      if i = j then 1 else 0)
    (hb : ∀ i j, finiteWeightedInner (fun y : J → S => ∏ k, w (Sum.inr k) (y k)) (b i) (b j) =
      if i = j then 1 else 0)
    (hfull : ∀ x y, f (Sum.elim x y) = ∑ i, (c i : ℂ) * (a i x*b i y))
    (hF : ∀ x, F x = ∑ i : ↥T, (c i.val : ℂ) *
      a i.val (fun j => x (Sum.inl j))*b i.val (fun j => x (Sum.inr j)))
    (hc : ∀ i, 0 < c i) (hcs : ∀ i : ↥T, c i.val^2 ≤ 1-δ)
    (hct : ∑ i : ↥T, c i.val^2 ≤ 1)
    (hBound : ∀ (i : ↥T) x, ‖b i.val x‖ ≤ M/c i.val)
    (hQ : ρ^4 ≤ wordSwapEnergy w f f)
    (hsmall : wordSwapFourthNorm w (f-F) ≤ (δ/48)*wordSwapFourthNorm w f) :
    let v (j : J) := w (Sum.inr j)
    let u (x : I → S) := ∏ i, w (Sum.inl i) (x i)
    let l := √(δ*ρ^4/10)
    let n := (Fintype.card (↥T) : ℝ)
    ∃ (G : (I → S) → ℂ) (H : (J → S) → ℂ) (d : ℝ),
      (∑ x, u x*‖G x‖^2) = 1 ∧ wordL2Energy v H = 1 ∧
      (1+δ/6)*wordSwapEnergy w f f ≤ wordSwapEnergy v H H ∧
      (∀ x, ‖H x‖ ≤ M/l + n*M/ρ) ∧
      min l (ρ/√n) ≤ d ∧ 0 < d ∧
      ∀ y, finiteWeightedInner u (fun x => f (Sum.elim x y)) G = (d : ℂ)*H y := by
  classical
  let v (j : J) := w (Sum.inr j)
  let u (x : I → S) := ∏ i, w (Sum.inl i) (x i)
  let Z (x : I → S) (y : J → S) := f (Sum.elim x y)
  let l := √(δ*ρ^4/10)
  let n := (Fintype.card (↥T) : ℝ)
  let Q := wordSwapEnergy w f f
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hl : 0 < l := Real.sqrt_pos.mpr (by positivity)
  have hv (j x) : 0 ≤ v j x := hw (Sum.inr j) x
  have hq : 0 < Q := (pow_pos hρ _).trans_le hQ
  have haT (i j : ↥T) : finiteWeightedInner u (a i.val) (a j.val) =
      if i = j then 1 else 0 := by
    by_cases he : i = j
    · subst j; simpa using ha i.val i.val
    · have hv : i.val ≠ j.val := fun h => he (Subtype.ext h)
      simpa [he,hv] using ha i.val j.val
  have hbT (i : ↥T) : wordL2Energy v (b i.val) = 1 :=
    (normalized_schmidt_diagonal_probe u v Z a b c ha hb hfull i.val).2.1
  have H := low_residual_word_spectrum w f F (fun i : ↥T => a i.val) (fun i => b i.val)
    (fun i => c i.val) δ hw haT hbT hF hδ hδ₁ hq hcs hct hsmall
  have hInc : ρ^4 ≤ (1+δ/6)*Q :=
    hQ.trans (le_mul_of_one_le_left hq.le (by linarith))
  rcases H with ⟨i,hi,hgain⟩ | hm
  · obtain ⟨hunitA,hunitB,hcol⟩ := normalized_schmidt_diagonal_probe u v Z a b c ha hb hfull i.val
    have hd : l ≤ c i.val := by
      rw [Real.sqrt_le_iff]
      refine ⟨(hc i.val).le,?_⟩
      exact ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hQ hδ.le) (by norm_num)).trans hi.le)
    refine ⟨a i.val,b i.val,c i.val,hunitA,hunitB,?_,?_,(min_le_left _ _).trans hd,hc _,hcol⟩
    · exact (mul_le_mul_of_nonneg_right (by linarith : 1+δ/6 ≤ 1+δ/2) hq.le).trans hgain
    · intro x
      exact (hBound i x).trans ((div_le_div_of_nonneg_left hM hl hd).trans
        (le_add_of_nonneg_right (div_nonneg (mul_nonneg hn hM) hρ.le)))
  · obtain ⟨g,h,d,hunitG,hunitH,hgain,hBound',hd,hcol⟩ :=
      normalized_schmidt_spectral_mix_probe u v Z a b c T ρ M ((1+δ/6)*Q)
        hv hρ hM ha hb hc hct hBound hfull hInc hm
    have hT : 0 < n := by
      by_contra! h
      have h0 : n = 0 := le_antisymm h hn
      change (Fintype.card (↥T) : ℝ) = 0 at h0
      have he : Fintype.card (↥T) = 0 := by exact_mod_cast h0
      let : IsEmpty (↥T) := Fintype.card_eq_zero_iff.mp he
      unfold spectralDiagonal spectralOffDiagonal at hm
      simp at hm
      exact (not_le_of_gt (hInc.trans_lt' (pow_pos hρ 4))) hm
    exact ⟨g,h,d,hunitG,hunitH,hgain,fun x => (hBound' x).trans
      (le_add_of_nonneg_left (div_nonneg hM hl.le)),(min_le_right _ _).trans hd,
      (div_pos hρ (Real.sqrt_pos.mpr hT)).trans_le hd,hcol⟩

end Green17
#print axioms Green17.low_residual_right_probe
