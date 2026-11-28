module
public import Green17.SwapPhaseExpansion
public import Green17.PhaseProbeBounds

/-! Select an actual finite phase vector from the exact mixed-term gain. -/
public section
open scoped BigOperators
namespace Green17

theorem wordSwapFour_scaled_pair_real {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f g : (I → S) → ℂ) (c d : ℝ) :
    wordSwapFour w (fun x => (c:ℂ)*f x) (fun x => (d:ℂ)*g x)
      (fun x => (c:ℂ)*f x) (fun x => (d:ℂ)*g x) =
        ((c^2*d^2*wordSwapEnergy w f g : ℝ):ℂ) := by
  rw [wordSwapFour_scale_phase, wordSwapFour_repeated]
  have hc : star (c:ℂ) = (c:ℂ) := Complex.conj_ofReal _
  have hd : star (d:ℂ) = (d:ℂ) := Complex.conj_ofReal _
  simp only [star_mul,hc,hd,Complex.ofReal_mul,Complex.ofReal_pow]
  ring

theorem phase_mix_mean_real {I S K : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    [Fintype K] [DecidableEq K] (w : I → S → ℝ) (b : K → (I → S) → ℂ) (c : K → ℝ) :
    let h (i : K) (x : I → S) := (c i:ℂ)*b i x
    let p (i : K) := c i^2
    let A (i j : K) := wordSwapEnergy w (b i) (b j)
    (∑ ω : K → Fin 4, wordSwapEnergy w (phaseMix h ω) (phaseMix h ω)) /
      (4:ℝ)^Fintype.card K = spectralDiagonal p A+2*spectralOffDiagonal p A := by
  dsimp only
  let h (i : K) (x : I → S) := (c i:ℂ)*b i x
  let p (i : K) := c i^2
  let A (i j : K) := wordSwapEnergy w (b i) (b j)
  have H := wordSwapEnergy_phaseMix_ordered w h
  have hscale (i j : K) : wordSwapFour w (h i) (h j) (h i) (h j) =
      ((p i*p j*A i j : ℝ):ℂ) := wordSwapFour_scaled_pair_real w _ _ _ _
  have hdiag (i : K) : wordSwapFour w (h i) (h i) (h i) (h i) =
      ((p i^2*A i i : ℝ):ℂ) := by
    rw [hscale, pow_two]
  have hoff (i j : K) :
      (if i = j then (0:ℂ) else wordSwapFour w (h i) (h j) (h i) (h j)) =
      ((if i = j then 0 else p i*p j*A i j : ℝ):ℂ) := by
    by_cases h' : i = j <;> simp [h',hscale]
  apply Complex.ofReal_injective
  unfold fourthPhaseExpect at H
  simp_rw [hdiag,hoff] at H
  simpa only [h,p,A,spectralDiagonal,spectralOffDiagonal,Complex.ofReal_div,
    Complex.ofReal_sum,Complex.ofReal_pow,Complex.ofReal_ofNat,Complex.ofReal_add,Complex.ofReal_mul] using H

/-- A large doubled mixed score yields one actual phase mixture with
at least that swap energy. -/
theorem phase_mix_exists_of_score {I S K : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    [Fintype K] [DecidableEq K] (w : I → S → ℝ) (b : K → (I → S) → ℂ) (c : K → ℝ)
    (M : ℝ) (hM : M ≤ spectralDiagonal (fun i => c i^2) (fun i j => wordSwapEnergy w (b i) (b j)) +
      2*spectralOffDiagonal (fun i => c i^2) (fun i j => wordSwapEnergy w (b i) (b j))) :
    ∃ ω : K → Fin 4, M ≤ wordSwapEnergy w
      (phaseMix (fun i x => (c i:ℂ)*b i x) ω) (phaseMix (fun i x => (c i:ℂ)*b i x) ω) := by
  let D (ω : K → Fin 4) := wordSwapEnergy w
    (phaseMix (fun i x => (c i:ℂ)*b i x) ω) (phaseMix (fun i x => (c i:ℂ)*b i x) ω)
  obtain ⟨ω,_,hω⟩ := Finset.exists_max_image (Finset.univ : Finset (K → Fin 4)) D Finset.univ_nonempty
  refine ⟨ω,?_⟩
  have H := phase_mix_mean_real w b c
  change (∑ ω, D ω)/(4:ℝ)^Fintype.card K = _ at H
  rw [← H] at hM
  refine hM.trans ?_
  apply (div_le_iff₀ (by positivity : 0 < (4:ℝ)^Fintype.card K)).2
  calc
    _ ≤ ∑ _ : K → Fin 4, D ω := Finset.sum_le_sum fun a _ => hω a (Finset.mem_univ a)
    _ = _ := by
      change (∑ _ : K → Fin 4,D ω) = D ω*(4:ℝ)^Fintype.card K
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin,
        Nat.cast_pow,Nat.cast_ofNat]
      ring

end Green17
