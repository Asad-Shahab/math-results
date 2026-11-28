module
public import Green17.VertexVoteError

/-! Combine endpoint vote errors and cross-neighborhood consistency under
independent conditional neighbors. -/
public section
open scoped BigOperators
namespace Green17
namespace EdgeVoteError
open Classical VotingBessel VoteMismatchGeometry
variable {X I L : Type*} [Fintype X] [Fintype I]

@[expose] noncomputable def twoWeights (w v : X → ℝ) (q : X × X) : ℝ :=
  w q.1 * v q.2

@[expose] noncomputable def selfError (b : I → X → Bool) (F : I → X → L)
    (d : L → L → ℝ) (g : I → L) (a : X) : ℝ :=
  observedLoss b d (fun i => F i a) g a a

omit [Fintype X] in
theorem observed_vote_difference_le (b : I → X → Bool) (F : I → X → L)
    (d : L → L → ℝ) (g h : I → L) (a c : X)
    (h0 : ∀ x y, 0 ≤ d x y) (hs : ∀ x y, d x y = d y x)
    (ht : ∀ x y z, d x z ≤ 2 * (d x y + d z y)) :
    observedLoss b d g h a c ≤
      4 * (selfError b F d g a + mismatch b F d a c + selfError b F d h c) := by
  simp only [selfError,mismatch,observedLoss,and_self,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases ha : b i a = true <;> by_cases hc : b i c = true <;> simp [ha,hc,h0]
  have h1 := ht (g i) (F i a) (h i)
  have h2 := ht (h i) (F i c) (F i a)
  rw [hs (g i) (F i a)] at h1
  rw [hs (h i) (F i c)] at h2
  linarith [h0 (F i a) (g i)]

theorem product_indicator_avg (w v : X → ℝ) (P Q : X → Prop) (f g : X → ℝ) :
    avg (twoWeights w v)
      (fun x => indicator (fun q : X × X => P q.1 ∧ Q q.2) x * (f x.1*g x.2)) =
      avg w (fun x => indicator P x * f x) * avg v (fun x => indicator Q x * g x) := by
  simp only [avg,Fintype.sum_prod_type,Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  by_cases ha : P a <;> by_cases hc : Q c <;> simp [indicator,twoWeights,ha,hc]
  ring

theorem product_condition_mass (w v : X → ℝ) (P Q : X → Prop) :
    avg (twoWeights w v) (indicator (fun q : X × X => P q.1 ∧ Q q.2)) =
      avg w (indicator P) * avg v (indicator Q) := by
  simpa using product_indicator_avg w v P Q (fun _ => 1) (fun _ => 1)

theorem average_observed_vote_difference_le
    (w v : X → ℝ) (P Q : X → Prop) (b : I → X → Bool) (F : I → X → L)
    (d : L → L → ℝ) (g h : I → L)
    (hw : ∀ a, 0 ≤ w a) (hv : ∀ a, 0 ≤ v a)
    (h0 : ∀ x y, 0 ≤ d x y) (hs : ∀ x y, d x y = d y x)
    (ht : ∀ x y z, d x z ≤ 2 * (d x y + d z y)) :
    let W := twoWeights w v
    let E : X × X → Prop := fun q => P q.1 ∧ Q q.2
    let U := avg w (fun a => indicator P a * selfError b F d g a)
    let U' := avg v (fun a => indicator Q a * selfError b F d h a)
    let V := avg W (fun q => indicator E q * mismatch b F d q.1 q.2)
    avg W (fun q => indicator E q * observedLoss b d g h q.1 q.2) ≤
      4*(U * avg v (indicator Q) + V + avg w (indicator P) * U') := by
  dsimp only
  let W := twoWeights w v
  let E : X × X → Prop := fun q => P q.1 ∧ Q q.2
  let u := selfError b F d g
  let z := selfError b F d h
  have H := avg_mono W
    (fun q => indicator E q * observedLoss b d g h q.1 q.2)
    (fun q => indicator E q * (4*(u q.1 + mismatch b F d q.1 q.2 + z q.2)))
    (fun q => mul_nonneg (hw _) (hv _))
    (fun q => mul_le_mul_of_nonneg_left (observed_vote_difference_le b F d g h _ _ h0 hs ht)
      (by by_cases hq : E q <;> simp [indicator,hq]))
  refine H.trans_eq ?_
  have hleft : avg W (fun q => indicator E q * u q.1) =
      avg w (fun a => indicator P a * u a) * avg v (indicator Q) := by
    simpa [W,E] using product_indicator_avg w v P Q u (fun _ => 1)
  have hright : avg W (fun q => indicator E q * z q.2) =
      avg w (indicator P) * avg v (fun a => indicator Q a * z a) := by
    simpa [W,E] using product_indicator_avg w v P Q (fun _ => 1) z
  calc
    _ = 4 * avg W (fun q => (indicator E q * u q.1 +
        indicator E q * mismatch b F d q.1 q.2) + indicator E q * z q.2) := by
      rw [← avg_const_mul]
      apply avg_congr
      intro q
      ring
    _ = _ := by
      rw [avg_add,avg_add,hleft,hright]

omit [Fintype X] in
theorem intersection_reveal_match (b : I → X → Bool) (d : L → L → ℝ)
    (g h : I → L) (q : X × X) :
    (∑ i, bit (fun j (q : X × X) => b j q.1 && b j q.2) i q * d (g i) (h i)) =
      observedLoss b d g h q.1 q.2 := by
  apply Finset.sum_congr rfl
  intro i _
  cases ha : b i q.1 <;> cases hc : b i q.2 <;> simp [bit,ha,hc]

#print axioms observed_vote_difference_le
#print axioms average_observed_vote_difference_le
end EdgeVoteError
end Green17
