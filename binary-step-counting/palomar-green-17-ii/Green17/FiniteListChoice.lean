module
public import Green17.ProductVoteMoments

/-! Derandomize simultaneous selections from uniform bounded shortlists.
Distinct endpoints receive independent choices; an identical endpoint uses
one label and may satisfy the consistency condition on the diagonal. -/
public section
open scoped BigOperators
namespace Green17
namespace FiniteListChoice
open Classical VotingBessel ProductVoteMoments
variable {X Z : Type*} [Fintype X] [Fintype Z] [DecidableEq X]

theorem exists_choice_average (w : Z → ℝ) (l r : Z → X)
    (A : Z → Prop) (N : ℕ) (hN : 0 < N)
    (C : Z → Fin N → Fin N → Prop)
    (hw : ∀ z, 0 ≤ w z)
    (hdiag : ∀ z, A z → l z = r z → ∀ q, C z q q)
    (hwitness : ∀ z, A z → ∃ a b, C z a b) :
    ∃ f : X → Fin N,
      (∑ z, if A z then w z else 0) / (N:ℝ)^2 ≤
        ∑ z, if A z ∧ C z (f (l z)) (f (r z)) then w z else 0 := by
  let h : X → Fin N → ℝ := fun _ _ => (N:ℝ)⁻¹
  let W := wordMass h
  have hz : 0 < (N:ℝ) := by exact_mod_cast hN
  have htotal (i : X) : ∑ a, h i a = 1 := by
    simp [h,hz.ne',nsmul_eq_mul]
  have hW : ∑ f, W f = 1 := wordMass_total h htotal
  have hW0 (f : X → Fin N) : 0 ≤ W f := wordMass_nonneg h (fun _ _ => inv_nonneg.mpr hz.le) f
  let win (z : Z) (f : X → Fin N) := indicator (fun g => A z ∧ C z (g (l z)) (g (r z))) f
  have hnear (z : Z) : (if A z then ((N:ℝ)⁻¹)^2 else 0) ≤ avg W (win z) := by
    by_cases hA : A z
    · simp only [hA,ite_true]
      by_cases he : l z = r z
      · have hone : avg W (win z) = 1 := by
          rw [← avg_const W hW 1]
          apply avg_congr
          intro f
          simp [win,indicator,hA,he,hdiag z hA he]
        rw [hone]
        exact pow_le_one₀ (inv_nonneg.mpr hz.le) (inv_le_one_of_one_le₀ (by exact_mod_cast hN)) 
      · obtain ⟨a,b,hab⟩ := hwitness z hA
        let q₁ (j : Fin N) : ℝ := if j = a then 1 else 0
        let q₂ (j : Fin N) : ℝ := if j = b then 1 else 0
        have h₁ : (∑ j, h (l z) j * q₁ j) = (N:ℝ)⁻¹ := by
          simp [h,q₁,mul_ite,Finset.sum_ite_eq']
        have h₂ : (∑ j, h (r z) j * q₂ j) = (N:ℝ)⁻¹ := by
          simp [h,q₂,mul_ite,Finset.sum_ite_eq']
        have hE := avg_two_coords h q₁ q₂ (l z) (r z) he htotal
        rw [h₁,h₂,← pow_two] at hE
        rw [← hE]
        apply avg_mono W _ _ hW0
        intro f
        by_cases hfa : f (l z) = a <;> by_cases hfb : f (r z) = b <;>
          have h0 : 0 ≤ win z f := by
            unfold win indicator
            split <;> norm_num
        · simp [q₁,q₂,win,indicator,hA,hfa,hfb,hab]
        · simpa [q₁,q₂,hfa,hfb] using h0
        · simpa [q₁,q₂,hfa,hfb] using h0
        · simpa [q₁,q₂,hfa,hfb] using h0
    · simp [hA,win,indicator,avg]
  let value (f : X → Fin N) : ℝ := ∑ z, if A z ∧ C z (f (l z)) (f (r z)) then w z else 0
  have hl : (∑ z, if A z then w z else 0)/(N:ℝ)^2 ≤ avg W value := by
    rw [div_eq_mul_inv, ← inv_pow,Finset.sum_mul]
    calc
      _ ≤ ∑ z, w z * avg W (win z) := by
        apply Finset.sum_le_sum
        intro z _
        have hz' := mul_le_mul_of_nonneg_left (hnear z) (hw z)
        by_cases hA : A z <;> simpa [hA] using hz'
      _ = avg W value := by
        simp_rw [← avg_const_mul]
        rw [← avg_sum]
        apply avg_congr
        intro f
        apply Finset.sum_congr rfl
        intro z _
        by_cases hh : A z ∧ C z (f (l z)) (f (r z)) <;> simp [win,indicator,hh]
  have hne : (Finset.univ : Finset (X → Fin N)).Nonempty := by
    refine ⟨fun _ => ⟨0,hN⟩,Finset.mem_univ _⟩
  obtain ⟨f,_,hf⟩ := Finset.exists_max_image (Finset.univ : Finset (X → Fin N)) value hne
  refine ⟨f,hl.trans ?_⟩
  change avg W value ≤ value f
  rw [← avg_const W hW (value f)]
  exact avg_mono W _ _ hW0 (fun g => hf g (Finset.mem_univ _))

#print axioms exists_choice_average
end FiniteListChoice
end Green17
