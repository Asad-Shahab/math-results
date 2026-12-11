module
public import Green17.DirectProductMaskLaw

/-! Reverse-thinning and averaging transfer from shared-mask agreement to
noisy endpoint agreement. -/
public section
open scoped BigOperators
namespace Green17
open Classical

private theorem directMaskReverse_project_mass (p s : ℝ) (a b c : Bool) :
    (∑ d : Bool, if ((a && b) && d) = c then
      bernoulliBitMass (directMaskReverseRetain p s) d else 0) =
        directMaskReverse p s a b c := by
  cases a <;> cases b <;> cases c <;> simp [directMaskReverse,bernoulliBitMass]

/-- A shared-mask success of tolerance T controls the full mismatch,
multiplied by the conditional success probability, uniformly in dimension. -/
theorem directMaskReverse_mismatch_mul_mass {I : Type*} [Fintype I] [DecidableEq I]
    (p s M T : ℝ) (hs : 0 < s) (hsp : s < p) (hp1 : p < 1) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (a b : I → Bool) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ M)
    (hsupp : ∀ i, (a i && b i) = false → w i = 0) :
    let k := directMaskReverseRetain p s
    (∑ i, w i) * (∑ c : I → Bool,
      if (∑ i, w i*realBit (c i)) ≤ T then ∏ i, directMaskReverse p s (a i) (b i) (c i) else 0) ≤
        2*T/k+4*M/k := by
  dsimp only
  let k := directMaskReverseRetain p s
  let F (c : I → Bool) : ℝ := if (∑ i, w i*realBit (c i)) ≤ T then 1 else 0
  have hk := directMaskReverseRetain_mem p s hs hsp hp1
  have hinv (c : I → Bool) : F (fun i => (a i && b i) && c i) = F c := by
    have he : (∑ i, w i*realBit ((a i && b i) && c i)) = ∑ i, w i*realBit (c i) := by
      apply Finset.sum_congr rfl
      intro i _
      cases hi : a i && b i with
      | false => simp [hsupp i hi]
      | true => simp
    unfold F
    rw [he]
  have H := productWord_sum_pushforward (fun i (d : Bool) => (a i && b i) && d)
    (fun _ => bernoulliBitMass k) F
  simp only [hinv, k, directMaskReverse_project_mass] at H
  have hEq :
      (∑ c : I → Bool, if (∑ i, w i*realBit (c i)) ≤ T then
        bernoulliWordMass k c else 0) =
        ∑ c : I → Bool, if (∑ i, w i*realBit (c i)) ≤ T then
          ∏ i, directMaskReverse p s (a i) (b i) (c i) else 0 := by
    simpa [F,bernoulliWordMass,k,mul_ite] using H
  rw [← hEq]
  exact bernoulli_reverse_subsample k M T hk.1 hk.2.le hM hT w hw

/-- A shared-mask test succeeding with probability ε transfers to noisy
endpoint consistency with probability at least ε/2. -/
theorem directMask_success_to_noisy_endpoint {I : Type*} [Fintype I] [DecidableEq I]
    (p s M T ε : ℝ) (hs : 0 < s) (hsp : s < p) (hp1 : p < 1)
    (hM : 0 ≤ M) (hT : 0 ≤ T) (hε : 0 < ε)
    (w : (I → Bool) → (I → Bool) → I → ℝ)
    (hw : ∀ a b i, 0 ≤ w a b i ∧ w a b i ≤ M)
    (hsupp : ∀ a b i, (a i && b i) = false → w a b i = 0)
    (hgood : ε ≤ ∑ a : I → Bool, ∑ b : I → Bool, ∑ c : I → Bool,
      if (∑ i, w a b i * realBit (c i)) ≤ T then
        ∏ i, directMaskForward p s (c i) (a i) (b i) else 0) :
    let k := directMaskReverseRetain p s
    let K := 2*T/k+4*M/k
    let D := 2*(K+1)/ε
    ε/2 ≤ ∑ a : I → Bool, ∑ b : I → Bool,
      if (∑ i, w a b i) ≤ D then
        (∏ i, bernoulliBitMass p (a i)) * ∏ i, bitNoiseKernel p (directMaskNoise p s) (a i) (b i)
      else 0 := by
  dsimp only
  let k := directMaskReverseRetain p s
  let K := 2*T/k+4*M/k
  let D := 2*(K+1)/ε
  let U (a : I → Bool) := ∏ i, bernoulliBitMass p (a i)
  let V (a b : I → Bool) := ∏ i, bitNoiseKernel p (directMaskNoise p s) (a i) (b i)
  let Q (a b : I → Bool) := U a * V a b
  let S (a b : I → Bool) := ∑ i, w a b i
  let P (a b : I → Bool) := ∑ c : I → Bool, if (∑ i, w a b i * realBit (c i)) ≤ T
    then ∏ i, directMaskReverse p s (a i) (b i) (c i) else 0
  let kcond (a b : Bool) := if a && b then k else 0
  have hk := directMaskReverseRetain_mem p s hs hsp hp1
  have hkp : 0 < k := hk.1
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hQ (a b : I → Bool) : 0 ≤ Q a b := by
    apply mul_nonneg
    · apply Finset.prod_nonneg
      intro i _
      cases a i
      · exact sub_nonneg.mpr hp1.le
      · exact (hs.trans hsp).le
    · apply Finset.prod_nonneg
      intro i _
      have hell := directMaskNoise_mem p s hs hsp hp1
      apply add_nonneg
      · split <;> first | exact hell.1.le | exact le_rfl
      · apply mul_nonneg (sub_nonneg.mpr hell.2.le)
        cases b i
        · exact sub_nonneg.mpr hp1.le
        · exact (hs.trans hsp).le
  have hQV (a : I → Bool) : ∑ b, V a b = 1 := by
    unfold V
    rw [← Fintype.prod_sum (fun i b => bitNoiseKernel p (directMaskNoise p s) (a i) b)]
    simp only [bitNoiseKernel_total,Finset.prod_const_one]
  have hQsum : ∑ a, ∑ b, Q a b = 1 := by
    simp only [Q,← Finset.mul_sum,hQV,mul_one]
    exact bernoulliWordMass_total p
  have hr (a b c : I → Bool) : 0 ≤ ∏ i, directMaskReverse p s (a i) (b i) (c i) := by
    apply Finset.prod_nonneg
    intro i _
    have hcond : 0 ≤ kcond (a i) (b i) ∧ kcond (a i) (b i) ≤ 1 := by
      unfold kcond
      split
      · exact ⟨hk.1.le,hk.2.le⟩
      · exact ⟨le_rfl,zero_le_one⟩
    cases c i
    · exact sub_nonneg.mpr hcond.2
    · exact hcond.1
  have hP0 (a b : I → Bool) : 0 ≤ P a b := by
    exact Finset.sum_nonneg fun c _ => by split <;> first | exact hr a b c | exact le_rfl
  have hP1 (a b : I → Bool) : P a b ≤ 1 := by
    rw [← directMaskReverse_word_total p s a b]
    exact Finset.sum_le_sum fun c _ => by split <;> first | exact hr a b c | exact le_rfl
  have hbound (a b : I → Bool) : S a b*P a b ≤ K :=
    directMaskReverse_mismatch_mul_mass p s M T hs hsp hp1 hM hT a b (w a b) (hw a b) (hsupp a b)
  have hlarge (a b : I → Bool) (hab : ¬S a b ≤ D) : P a b ≤ ε/2 := by
    have hx := (mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge hab)) (hP0 a b)).trans (hbound a b)
    have hDε : D*(ε/2) = K+1 := by dsimp [D]; field_simp
    apply (mul_le_mul_iff_left₀ hD).mp
    rw [mul_comm (P a b) D,mul_comm (ε/2) D,hDε]
    linarith
  have hmean : ε ≤ ∑ a, ∑ b, Q a b*P a b := by
    refine hgood.trans_eq ?_
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    unfold P
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [directMaskBayesWordLaw p s hs hsp hp1]
    split <;> simp [Q,U,V]
  change ε/2 ≤ ∑ a, ∑ b, if S a b ≤ D then Q a b else 0
  have hPt (a b : I → Bool) : Q a b*P a b ≤ (if S a b ≤ D then Q a b else 0)+Q a b*(ε/2) := by
    by_cases hab : S a b ≤ D
    · rw [ite_eq_left hab]
      have hx := mul_le_of_le_one_right (hQ a b) (hP1 a b)
      linarith [mul_nonneg (hQ a b) (by positivity : 0 ≤ ε/2)]
    · rw [ite_eq_right hab,zero_add]
      exact mul_le_mul_of_nonneg_left (hlarge a b hab) (hQ a b)
  have H := hmean.trans (Finset.sum_le_sum (s := Finset.univ) fun a _ =>
    Finset.sum_le_sum (s := Finset.univ) fun b _ => hPt a b)
  simp only [Finset.sum_add_distrib,← Finset.sum_mul,hQsum,one_mul] at H
  linarith

end Green17
