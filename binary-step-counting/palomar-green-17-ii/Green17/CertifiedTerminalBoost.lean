module
public import Green17.SwapUnitNormalization
public import Green17.SchmidtProbeFreezeBridge

/-! Apply the low-residual theorem to an actual terminal Schmidt
certificate, with uniform bounds depending on its rank budget only. -/
public section
open scoped BigOperators
namespace Green17

theorem certified_terminal_boost {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    (m : Finset I) (w : I → S → ℝ) (f g : (I → S) → ℂ) (r : ℕ)
    (ρ M γ : ℝ) (hw : ∀ i x, 0 ≤ w i x) (h1 : ∀ i, ∑ x, w i x = 1)
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hM : 0 ≤ M) (hγ : 0 ≤ γ)
    (he : 0 < wordL2Energy w f)
    (hcert : IsTopMaskSchmidt m w f g r)
    (hQ : ρ^4 ≤ (HalfSwapState.normalizedSwap w f)^2)
    (hQ₁ : (HalfSwapState.normalizedSwap w f)^2 ≤ (981:ℝ)/1000)
    (hres : √(wordSwapEnergy w (f-g) (f-g)) ≤ γ*wordL2Energy w f)
    (hcut : √γ ≤ ((ρ/1000)^2/48)*ρ)
    (hbound : ∀ x, ‖f x‖ ≤ M*√(wordL2Energy w f)) :
    let E := wordL2Energy w f
    let k := (√E)⁻¹
    let δ := (ρ/1000)^2
    let l := √(δ*ρ^4/10)
    let M' := 2*M + (M/l + r*M/ρ)
    let d₀ := min (1/2) (min l (ρ/√(r:ℝ)))
    let q := (1+δ/6)*(HalfSwapState.normalizedSwap w f)^2
    HasBoostedFactor (maskWeight m w) (fun (i : {i : I // i ∉ m}) => w i.val)
      (fun y x => (k:ℂ)*f ((maskWords m).symm (y,x))) q M' d₀ ∨
    HasBoostedFactor (outsideWeight m w) (fun (i : ↥m) => w i.val)
      (fun x y => (k:ℂ)*f ((maskWords m).symm (y,x))) q M' d₀ := by
  classical
  dsimp only
  let E := wordL2Energy w f
  let k := (√E)⁻¹
  let δ := (ρ/1000)^2
  let l := √(δ*ρ^4/10)
  let e := maskSumEquiv m
  let W (i : {i : I // i ∉ m} ⊕ ↥m) := w (e i)
  let F (x : ({i : I // i ∉ m} ⊕ ↥m) → S) := (k:ℂ)*f (wordReindex e x)
  let G (x : ({i : I // i ∉ m} ⊕ ↥m) → S) := (k:ℂ)*g (wordReindex e x)
  have hs : 0 < √E := Real.sqrt_pos.mpr he
  have hk : 0 < k := inv_pos.mpr hs
  have hW i x : 0 ≤ W i x := hw (e i) x
  have hRI (x : ({i : I // i ∉ m} ⊕ ↥m) → S) :
      (wordReindex (S := S) e.symm).symm x = wordReindex e x := by funext i; rfl
  have hu := normalizedSwap_scale_unit w f hw he
  obtain ⟨eig,c,a,b,T,hr,hc,ha,hb,hF,hG,hE⟩ :=
    maskSchmidt_split_scale m w f g r k hk hcert
  have hUnit : wordL2Energy W F = 1 := by
    have H := wordL2Energy_reindex e.symm w (fun y => (k:ℂ)*f y)
    simpa only [W,F,hRI,Equiv.symm_symm,hu.1] using H.trans hu.1
  have hQe : wordSwapEnergy W F F = (HalfSwapState.normalizedSwap w f)^2 := by
    have H := wordSwapEnergy_reindex e.symm w (fun y => (k:ℂ)*f y) (fun y => (k:ℂ)*f y)
    simpa only [W,F,hRI,Equiv.symm_symm,hu.2] using H.trans hu.2
  have hnorm : ρ ≤ wordSwapFourthNorm W F := by
    apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (wordSwapFourthNorm_nonneg W F)
    rw [wordSwapFourthNorm_pow_four _ _ hW,hQe]
    exact hQ
  have hsmall : wordSwapFourthNorm W (F-G) ≤ δ/48*wordSwapFourthNorm W F := by
    have H := wordSwapFourthNorm_reindex e.symm w (fun y => (k:ℂ)*f y-(k:ℂ)*g y)
    have hp : wordSwapFourthNorm W (F-G) ≤ √γ := by
      change wordSwapFourthNorm W (fun x => (k:ℂ)*f (wordReindex e x) -
        (k:ℂ)*g (wordReindex e x)) ≤ _
      rw [show wordSwapFourthNorm W (fun x => (k:ℂ)*f (wordReindex e x) -
        (k:ℂ)*g (wordReindex e x)) = _ by simpa only [W,hRI,Equiv.symm_symm] using H]
      exact scaled_terminal_fourthNorm w f g hw he γ hγ hres
    exact hp.trans (hcut.trans (mul_le_mul_of_nonneg_left hnorm (by positivity)))
  have hB (x) : ‖F x‖ ≤ M := by
    change ‖(k:ℂ)*f (wordReindex e x)‖ ≤ M
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk]
    apply (mul_le_mul_of_nonneg_left (hbound _) hk.le).trans_eq
    change (√E)⁻¹*(M*√E) = M
    calc
      _ = M*((√E)⁻¹*√E) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hs.ne',mul_one]
  have hcs : ∑ i, c i^2 ≤ 1 := (wordSchmidt_square_sum W F a b c ha hb hF).le.trans_eq hUnit
  have hT : T.Nonempty := by
    by_contra! hn
    have hZ : G = 0 := by
      have hT' : T = ∅ := hn
      have : IsEmpty (↥T) := ⟨fun x => by have := x.property; simp [hT'] at this⟩
      funext x
      change ((k:ℂ)*g (wordReindex (maskSumEquiv m) x)) = 0
      have Hz := hG x
      dsimp only at Hz
      exact Hz.trans (by simp)
    rw [hZ, sub_zero] at hsmall
    have hδ : δ/48 < 1 := by
      dsimp [δ]
      have := pow_le_pow_left₀ (by positivity : 0 ≤ ρ/1000)
        (div_le_div_of_nonneg_right hρ₁ (by norm_num : (0:ℝ) ≤ 1000)) 2
      norm_num at *
      linarith
    exact (not_le_of_gt (mul_lt_of_lt_one_left (hρ.trans_le hnorm) hδ)) hsmall
  have hn : 0 < (Fintype.card (↥T) : ℝ) := by
    let : Nonempty (↥T) := ⟨⟨hT.choose,hT.choose_spec⟩⟩
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (↥T))
  have hnr : (Fintype.card (↥T) : ℝ) ≤ r := by exact_mod_cast (Fintype.card_coe T).le.trans hr
  have hQW : ρ^4 ≤ wordSwapEnergy W F F := by rwa [hQe]
  have hQW₁ : wordSwapEnergy W F F ≤ (981:ℝ)/1000 := by rwa [hQe]
  have H := low_residual_schmidt_boost W F G a b c T ρ M hW (fun i => h1 (e i))
    hρ hρ₁ hM hB ha hb hF hG hc hcs hQW hQW₁ hsmall
  have hd : min (1/2) (min l (ρ/√(r:ℝ))) ≤
      min (1/2) (min l (ρ/√(Fintype.card (↥T) : ℝ))) :=
    min_le_min le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_left hρ.le
      (Real.sqrt_pos.mpr hn) (Real.sqrt_le_sqrt hnr)))
  have hm : 2*M+(M/l+(Fintype.card (↥T) : ℝ)*M/ρ) ≤ 2*M+(M/l+r*M/ρ) :=
    add_le_add le_rfl (add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hnr hM) hρ.le))
  dsimp only at H
  rw [hQe] at H
  have hfxy (x : {i : I // i ∉ m} → S) (y : ↥m → S) :
      F (Sum.elim x y) = (k:ℂ)*f ((maskWords m).symm (y,x)) := by
    change (k:ℂ)*f (wordReindex (maskSumEquiv m) (Sum.elim x y)) = _
    rw [wordReindex_maskSumEquiv]
    rfl
  rcases H with ⟨b',a',d,hb',ha',hQ',hM',hd',hpos,hh⟩ | ⟨a',b',d,ha',hb',hQ',hM',hd',hpos,hh⟩
  · refine Or.inl ⟨b',a',d,hb',ha',hQ',fun x => (hM' x).trans hm,hd.trans hd',hpos,?_⟩
    intro x
    have hx := hh x
    change finiteWeightedInner (maskWeight m w) (fun y => F (Sum.elim x y)) b' = _ at hx
    rw [show (fun y => F (Sum.elim x y)) = (fun y => (k:ℂ)*f ((maskWords m).symm (y,x)))
      from funext (hfxy x)] at hx
    exact hx
  · refine Or.inr ⟨a',b',d,ha',hb',hQ',fun x => (hM' x).trans hm,hd.trans hd',hpos,?_⟩
    intro y
    have hx := hh y
    change finiteWeightedInner (outsideWeight m w) (fun x => F (Sum.elim x y)) a' = _ at hx
    rw [show (fun x => F (Sum.elim x y)) = (fun x => (k:ℂ)*f ((maskWords m).symm (y,x)))
      from funext (fun x => hfxy x y)] at hx
    exact hx

end Green17
#print axioms Green17.certified_terminal_boost
