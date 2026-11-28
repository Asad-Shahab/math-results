module
public import Green17.RestrictionEnergy
public import Green17.RestrictionPotential

/-! Instantiate the finite potential bound in the actual product space. -/
public section
open scoped BigOperators
namespace Green17

/-- A good restriction preserving potential and a positive amount of
energy, with a dimension-independent lower bound on its probability. -/
theorem word_restriction_potential_mass {I J S : Type*} [Fintype I] [Fintype J] [Fintype S]
    [DecidableEq I] [DecidableEq J]
    (w : I ⊕ J → S → ℝ) (f g : (I ⊕ J → S) → ℂ)
    (C δ B : ℝ) (hw : ∀ i a, 0 ≤ w i a) (hw₁ : ∀ i, ∑ a, w i a = 1)
    (hC : 0 < C) (hδ : 0 < δ) (hB : 0 < B) (hf : ∀ x, ‖f x‖ ≤ B)
    (hfE : 0 < wordL2Energy w f) :
    let v : J → S → ℝ := fun j => w (Sum.inr j)
    let p (x : I → S) := ∏ i, w (Sum.inl i) (x i)
    let E := wordL2Energy w f
    let G := wordL2Energy w g
    let e (x : I → S) := wordL2Energy v (restrictSumLeft f x)
    let d (x : I → S) := wordL2Energy v (restrictSumLeft g x)
    let s (x : I → S) :=
      √(wordSwapEnergy v (restrictSumLeft f x) (restrictSumLeft f x))
    let Φ := (C*√(wordSwapEnergy w f f)-G)/E
    let K := C+2*δ+G/E
    δ*E/(K*B^2) ≤ ∑ x, if Φ-2*δ ≤ (C*s x-d x)/e x ∧ δ*E/K ≤ e x then p x else 0 := by
  classical
  dsimp only
  let v : J → S → ℝ := fun j => w (Sum.inr j)
  let h₁ (j : J) (a : S) : 0 ≤ v j a := hw (Sum.inr j) a
  let h₂ (j : J) : (∑ a, v j a) = 1 := hw₁ (Sum.inr j)
  exact restrictionPotential_mass
    (fun x : I → S => ∏ i, w (Sum.inl i) (x i))
    (fun x => wordL2Energy v (restrictSumLeft f x))
    (fun x => wordL2Energy v (restrictSumLeft g x))
    (fun x => √(wordSwapEnergy v (restrictSumLeft f x) (restrictSumLeft f x)))
    C δ B (wordL2Energy w f) (wordL2Energy w g) (√(wordSwapEnergy w f f))
    (fun _ => Finset.prod_nonneg fun i _ => hw (Sum.inl i) _)
    (wordProductMass_total _ (fun i => hw₁ (Sum.inl i)))
    hC hδ hB hfE (wordL2Energy_nonneg w g hw) (Real.sqrt_nonneg _)
    (fun x => ⟨wordL2Energy_nonneg _ _ h₁,wordL2Energy_bound _ _ h₁ h₂ B (fun _ => hf _)⟩)
    (fun _ => wordL2Energy_nonneg _ _ h₁)
    (fun _ => ⟨Real.sqrt_nonneg _,sqrt_wordSwapEnergy_le_L2 _ _ h₁⟩)
    (wordL2Energy_restriction_mean w f) (wordL2Energy_restriction_mean w g)
    (wordSwapEnergy_sum_restriction_mono w f hw)

end Green17
