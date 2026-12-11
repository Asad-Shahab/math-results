module
public import Green17.HalfSwapTerminalScores
public import Green17.CertifiedTerminalBoost
public import Green17.SwapInductionParameters

/-! Uniform score improvement on each actual successful path. -/
public section
open scoped BigOperators
namespace Green17
namespace HalfSwapState

theorem successful_terminal_improvement {I S : Type}
    [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (C γ ρ a s B : ℝ) (N t : ℕ)
    (hw : ∀ i x, 0 < w i x) (hw1 : ∀ i, ∑ x, w i x = 1)
    (hC : 0 < C) (hγ : 0 < γ) (hγa : γ ≤ a) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hρ₂ : ρ^2 = a/2) (hcut : √γ ≤ ((ρ/1000)^2/48)*ρ)
    (ha : 0 < a) (has : a ≤ s) (hband : s < 98/100)
    (hsc : s ≤ normalizedSwap w f)
    (heboost : 1/C ≤ a*((ρ/1000)^2/6)/16) (hesmall : 1/C ≤ 1/1000)
    (hE : wordL2Energy w f = 1) (hB : 0 ≤ B) (hbound : ∀ x, ‖f x‖ ≤ B)
    (htN : t ≤ N) (hN : 2 ≤ (N:ℝ)*(γ^2/4))
    (color : I → Bool) (steps : Fin t → HalfAction I S)
    (hsteps : isFirstStopOnWord (next w f C γ hw) (Stop w f γ N) (IsGood w f C γ) t
      (initial color) steps) :
    let z := actionWalk (next w f C γ hw) t (initial color) steps
    let κ := (γ^2/8)/(C+γ^2/4+1)
    let v := z.weights w
    let g := z.target f
    let E := wordL2Energy v g
    let k := (√E)⁻¹
    let M := B / √(κ^N)
    let l := √((ρ/1000)^2*ρ^4/10)
    let M' := 2*M + (M/l + N*M/ρ)
    let d₀ := min (1/2) (min l (ρ/√(N:ℝ)))
    let Q := (s+1/C)^2
    let F := fun x => (k:ℂ)*g x
    κ^N ≤ E ∧ 0 < E ∧ 0 < d₀ ∧
    wordL2Energy v F = 1 ∧ (∀ x, ‖F x‖ ≤ M') ∧
    (s+1/C ≤ normalizedSwap v g ∨
      HasBoostedFactor (maskWeight z.split v) (fun (i : {i // i ∉ z.split}) => v i.val)
        (fun y x => F ((maskWords z.split).symm (y,x))) Q M' d₀ ∨
      HasBoostedFactor (outsideWeight z.split v) (fun (i : ↥z.split) => v i.val)
        (fun x y => F ((maskWords z.split).symm (y,x))) Q M' d₀) := by
  classical
  dsimp only
  let z := actionWalk (next w f C γ hw) t (initial color) steps
  let κ := (γ^2/8)/(C+γ^2/4+1)
  let v := z.weights w
  let g := z.target f
  let E := wordL2Energy v g
  let k := (√E)⁻¹
  let M := B / √(κ^N)
  let l := √((ρ/1000)^2*ρ^4/10)
  let M' := 2*M + (M/l + N*M/ρ)
  let d₀ := min (1/2) (min l (ρ/√(N:ℝ)))
  let F := fun x => (k:ℂ)*g x
  let Q := (s+1/C)^2
  let T := normalizedSwap v g
  let ξ := (ρ/1000)^2/6
  have hv i x : 0 ≤ v i x := (hw i.val x).le
  have hv1 i : ∑ x, v i x = 1 := hw1 i.val
  have hEp0 : 0 < wordL2Energy w f := by rw [hE]; norm_num
  have ⟨_,ht,hcert,hfloor,hEp,hscore,hstop⟩ :=
    successful_terminal_scores w f C γ N t hw hC hγ hEp0 htN hN (hγa.trans (has.trans hsc))
      color steps hsteps
  rw [hE,mul_one] at hfloor
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hM : 0 ≤ M := div_nonneg hB (Real.sqrt_nonneg _)
  have hl : 0 < l := by dsimp [l]; positivity
  have hNpos : 0 < (N:ℝ) := by exact_mod_cast ht.trans_le htN
  have hd₀ : 0 < d₀ := by dsimp [d₀]; exact lt_min (by norm_num) (lt_min hl (by positivity))
  have hleM : M ≤ M' := by
    dsimp [M']
    linarith [div_nonneg hM hl.le, div_nonneg (mul_nonneg hNpos.le hM) hρ.le]
  have hgB (x : HalfActive z.memory → S) : ‖g x‖ ≤ B := hbound _
  have hmb (x : HalfActive z.memory → S) : ‖g x‖ ≤ M * √E := by
    have hroot : √(κ^N) ≤ √E := Real.sqrt_le_sqrt hfloor
    have hpos : 0 < √(κ^N) := Real.sqrt_pos.mpr (pow_pos hκ _)
    have heq : M*√(κ^N) = B := div_mul_cancel₀ _ hpos.ne'
    exact (hgB x).trans (heq ▸ mul_le_mul_of_nonneg_left hroot hM)
  have hFunit : wordL2Energy v F = 1 := (normalizedSwap_scale_unit v g hv hEp).1
  have hFB (x : HalfActive z.memory → S) : ‖F x‖ ≤ M' := by
    have hk : 0 < k := inv_pos.mpr (Real.sqrt_pos.mpr hEp)
    change ‖(k:ℂ)*g x‖ ≤ _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk]
    refine ((mul_le_mul_of_nonneg_left (hmb x) hk.le).trans_eq ?_).trans hleM
    change (√E)⁻¹*(M*√E) = M
    calc
      _ = M*((√E)⁻¹*√E) := by ring
      _ = _ := by rw [inv_mul_cancel₀ (Real.sqrt_pos.mpr hEp).ne',mul_one]
  refine ⟨hfloor,hEp,hd₀,hFunit,hFB,?_⟩
  by_cases hraw : s+1/C ≤ T
  · exact Or.inl hraw
  right
  have hres : √(wordSwapEnergy v (g-z.approx) (g-z.approx)) ≤ γ*E := by
    rcases hstop with h | h
    · exact (hraw ((add_le_add hsc (le_refl (1/C))).trans h.2)).elim
    · exact h.2.le
  have hlow : s-1/C ≤ T := (sub_le_sub_right hsc _).trans hscore
  have hξ : 0 < ξ := by dsimp [ξ]; positivity
  have hξ₁ : ξ ≤ 1 := by
    dsimp [ξ]
    have H := pow_le_pow_left₀ (by positivity : 0 ≤ ρ/1000)
      (div_le_div_of_nonneg_right hρ₁ (by norm_num : (0:ℝ) ≤ 1000)) 2
    norm_num at H ⊢
    linarith
  have he : 0 ≤ 1/C := one_div_nonneg.mpr hC.le
  have hhalf : ρ^2 ≤ T := by
    rw [hρ₂]
    have H := mul_le_mul_of_nonneg_left hξ₁ ha.le
    change 1/C ≤ a*ξ/16 at heboost
    linarith
  have hQ : ρ^4 ≤ T^2 := by
    rw [show ρ^4 = (ρ^2)^2 by ring]
    exact pow_le_pow_left₀ (sq_nonneg _) hhalf 2
  have hQ₁ : T^2 ≤ (981:ℝ)/1000 := by
    have ht0 : 0 ≤ T := normalizedSwap_nonneg v g hv
    have hlt : T ≤ (981:ℝ)/1000 := by linarith [lt_of_not_ge hraw]
    have H := pow_le_pow_left₀ ht0 hlt 2
    exact H.trans (by norm_num)
  have hboost := certified_terminal_boost z.split v g z.approx t ρ M γ hv hv1 hρ hρ₁
    hM hγ.le hEp hcert hQ hQ₁ hres hcut hmb
  have hMt : 2*M + (M/l+t*M/ρ) ≤ M' := by
    dsimp [M']
    have htn : (t:ℝ) ≤ N := by exact_mod_cast htN
    exact add_le_add le_rfl (add_le_add le_rfl
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right htn hM) hρ.le))
  have hdt : d₀ ≤ min (1/2) (min l (ρ/√(t:ℝ))) := by
    have htpos : 0 < (t:ℝ) := by exact_mod_cast ht
    have htn : (t:ℝ) ≤ N := by exact_mod_cast htN
    exact min_le_min le_rfl (min_le_min le_rfl
      (div_le_div_of_nonneg_left hρ.le (Real.sqrt_pos.mpr htpos) (Real.sqrt_le_sqrt htn)))
  have hm (y : ℝ) (hy : 0 ≤ y) (hh : (1+ξ)*T^2 ≤ y^2) : Q ≤ y^2 := by
    have hy' := normalized_score_uniform_boost ha has hξ hξ₁ he heboost hlow hy hh
    exact pow_le_pow_left₀ (by linarith) hy' 2
  rcases hboost with ⟨P,H,d,hP,hH,hS,hHm,hd,hp,hh⟩ | ⟨P,H,d,hP,hH,hS,hHm,hd,hp,hh⟩
  · left
    refine ⟨P,H,d,hP,hH,?_,fun x => (hHm x).trans hMt,hdt.trans hd,hp,hh⟩
    let W := fun (i : {i // i ∉ z.split}) => v i.val
    have hnon := wordSwapEnergy_nonneg W H H (fun i x => hv i.val x)
    rw [← Real.sq_sqrt hnon]
    exact hm _ (Real.sqrt_nonneg _) (by rw [Real.sq_sqrt hnon]; exact hS)
  · right
    refine ⟨P,H,d,hP,hH,?_,fun x => (hHm x).trans hMt,hdt.trans hd,hp,hh⟩
    let W := fun (i : ↥z.split) => v i.val
    have hnon := wordSwapEnergy_nonneg W H H (fun i x => hv i.val x)
    rw [← Real.sq_sqrt hnon]
    exact hm _ (Real.sqrt_nonneg _) (by rw [Real.sq_sqrt hnon]; exact hS)

end HalfSwapState
end Green17
