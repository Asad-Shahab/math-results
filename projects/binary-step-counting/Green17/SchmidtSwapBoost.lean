module
public import Green17.DominantSchmidtProbe

/-! Unified low-residual factor improvement for the qualitative squared
overlap formulation. Small components need not be trimmed: a mixed probe
uses the coefficients themselves and only the growing side needs a sup bound. -/
public section
open scoped BigOperators
namespace Green17

@[expose] def HasBoostedFactor {A J S : Type*} [Fintype A] [Fintype J]
    [DecidableEq J] [Fintype S] (u : A → ℝ) (v : J → S → ℝ)
    (F : A → (J → S) → ℂ) (Q M d₀ : ℝ) : Prop :=
  ∃ (G : A → ℂ) (H : (J → S) → ℂ) (d : ℝ),
    (∑ x, u x*‖G x‖^2) = 1 ∧ wordL2Energy v H = 1 ∧
    Q ≤ wordSwapEnergy v H H ∧ (∀ x, ‖H x‖ ≤ M) ∧
    d₀ ≤ d ∧ 0 < d ∧
    ∀ y, finiteWeightedInner u (fun x => F x y) G = (d : ℂ)*H y

theorem low_residual_schmidt_boost {I J S K : Type*}
    [Fintype I] [Fintype J] [Fintype S] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (w : I ⊕ J → S → ℝ) (f F : (I ⊕ J → S) → ℂ)
    (a : K → (I → S) → ℂ) (b : K → (J → S) → ℂ) (c : K → ℝ)
    (T : Finset K) (ρ M : ℝ)
    (hw : ∀ i x, 0 ≤ w i x) (hw₁ : ∀ i, ∑ x, w i x = 1)
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hM : 0 ≤ M) (hMf : ∀ x, ‖f x‖ ≤ M)
    (ha : ∀ i j, finiteWeightedInner (fun x : I → S => ∏ k, w (Sum.inl k) (x k)) (a i) (a j) =
      if i = j then 1 else 0)
    (hb : ∀ i j, finiteWeightedInner (fun y : J → S => ∏ k, w (Sum.inr k) (y k)) (b i) (b j) =
      if i = j then 1 else 0)
    (hfull : ∀ x y, f (Sum.elim x y) = ∑ i, (c i : ℂ) * (a i x*b i y))
    (hF : ∀ x, F x = ∑ i : ↥T, (c i.val : ℂ) *
      a i.val (fun j => x (Sum.inl j))*b i.val (fun j => x (Sum.inr j)))
    (hc : ∀ i, 0 < c i) (hct : ∑ i, c i^2 ≤ 1)
    (hQ : ρ^4 ≤ wordSwapEnergy w f f) (hQ₁ : wordSwapEnergy w f f ≤ 981/1000)
    (hsmall : wordSwapFourthNorm w (f-F) ≤ ((ρ/1000)^2/48)*wordSwapFourthNorm w f) :
    let u (i : I) := w (Sum.inl i)
    let v (i : J) := w (Sum.inr i)
    let δ := (ρ/1000)^2
    let l := √(δ*ρ^4/10)
    let n := (Fintype.card (↥T) : ℝ)
    let m := 2*M + (M/l + n*M/ρ)
    let d₀ := min (1/2) (min l (ρ/√n))
    let Q := (1+δ/6)*wordSwapEnergy w f f
    HasBoostedFactor (fun y : J → S => ∏ j, v j (y j)) u
      (fun y x => f (Sum.elim x y)) Q m d₀ ∨
    HasBoostedFactor (fun x : I → S => ∏ i, u i (x i)) v
      (fun x y => f (Sum.elim x y)) Q m d₀ := by
  classical
  let u (i : I) := w (Sum.inl i)
  let v (i : J) := w (Sum.inr i)
  let δ := (ρ/1000)^2
  let l := √(δ*ρ^4/10)
  let n := (Fintype.card (↥T) : ℝ)
  let m := 2*M+(M/l+n*M/ρ)
  let Q := wordSwapEnergy w f f
  let aW (x : I → S) := ∏ i, u i (x i)
  let bW (y : J → S) := ∏ j, v j (y j)
  let G (x : I → S) (y : J → S) := f (Sum.elim x y)
  have hδ : 0 < δ := by positivity
  have hδ₁ : δ ≤ (1:ℝ)/1000000 := by
    dsimp [δ]
    exact (pow_le_pow_left₀ (by positivity : 0 ≤ ρ/1000)
      (div_le_div_of_nonneg_right hρ₁ (by norm_num : (0:ℝ) ≤ 1000)) 2).trans (by norm_num)
  have hfacts (i : K) : (∀ x, ‖a i x‖ ≤ M/c i) ∧ ∀ y, ‖b i y‖ ≤ M/c i :=
    schmidt_factor_sup_bound aW bW G a b c
      (fun x => Finset.prod_nonneg fun j _ => hw _ _)
      (fun x => Finset.prod_nonneg fun j _ => hw _ _)
      (wordProductMass_total u (fun i => hw₁ (Sum.inl i)))
      (wordProductMass_total v (fun i => hw₁ (Sum.inr i)))
      ha hb hfull i (hc i) M hM (fun _ _ => hMf _)
  by_cases hdom : ∃ j, 1-δ ≤ c j^2
  · obtain ⟨j,hj⟩ := hdom
    have hD : (1:ℝ)/2 ≤ c j := by
      nlinarith [show 0 ≤ c j from (hc j).le]
    have hM' : M/c j ≤ m := by
      have H := div_le_div_of_nonneg_left hM (show 0 < (1:ℝ)/2 by norm_num) hD
      calc
        _ ≤ M/(1/2) := H
        _ = 2*M := by ring
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
    obtain ⟨hA,hB,hGain⟩ := dominant_schmidt_probe w f a b c hw ha hb hfull hct j
      (hc j) ρ hρ hQ hQ₁ hj
    have hgain : (1+δ/6)*Q ≤ ((1001:ℝ)/1000)*Q :=
      mul_le_mul_of_nonneg_right (by linarith) ((pow_nonneg hρ.le 4).trans hQ)
    rcases hGain with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact Or.inl ⟨b j,a j,c j,hB,hA,hgain.trans h1,fun x => (hfacts j).1 x |>.trans hM',
        (min_le_left _ _).trans hD,hc j,h2⟩
    · exact Or.inr ⟨a j,b j,c j,hA,hB,hgain.trans h1,fun x => (hfacts j).2 x |>.trans hM',
        (min_le_left _ _).trans hD,hc j,h2⟩
  · have ht : ∑ i : ↥T, c i.val^2 ≤ 1 := by
      rw [Finset.sum_coe_sort T (fun i => c i^2)]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) (fun i _ _ => sq_nonneg _)).trans hct
    obtain ⟨g,h,d,hG,hH,hgain,hBound,hd,hpos,hcol⟩ :=
      low_residual_right_probe w f F a b c T δ ρ M hw hδ (by linarith) hρ hM ha hb hfull hF hc
        (fun i => (lt_of_not_ge (fun hi => hdom ⟨i.val,hi⟩)).le) ht
        (fun i => (hfacts i.val).2) hQ hsmall
    exact Or.inr ⟨g,h,d,hG,hH,hgain,fun x => (hBound x).trans
      (le_add_of_nonneg_left (by positivity)),(min_le_right _ _).trans hd,hpos,hcol⟩

end Green17
#print axioms Green17.low_residual_schmidt_boost
