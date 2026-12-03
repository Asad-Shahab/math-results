module
public import Green17.RestrictedVoteLoss
public import Green17.VoteGoodEdges

/-! Squared discrepancy on intersections and exact triangle estimates for
two- and three-edge consistency paths. -/
public section
open scoped BigOperators
namespace Green17
namespace VoteMismatchGeometry
open Classical
variable {X I L : Type*} [Fintype I]

@[expose] noncomputable def observedLoss (b : I → X → Bool) (d : L → L → ℝ)
    (f g : I → L) (a c : X) : ℝ :=
  ∑ i, if b i a = true ∧ b i c = true then d (f i) (g i) else 0

@[expose] noncomputable def mismatch (b : I → X → Bool) (F : I → X → L)
    (d : L → L → ℝ) (a c : X) : ℝ :=
  observedLoss b d (fun i => F i a) (fun i => F i c) a c

theorem mismatch_nonneg (b : I → X → Bool) (F : I → X → L)
    (d : L → L → ℝ) (hd : ∀ x y, 0 ≤ d x y) (a c : X) : 0 ≤ mismatch b F d a c := by
  apply Finset.sum_nonneg
  intro i _
  split <;> simp [hd]

theorem mismatch_symm (b : I → X → Bool) (F : I → X → L)
    (d : L → L → ℝ) (hd : ∀ x y, d x y = d y x) (a c : X) :
    mismatch b F d a c = mismatch b F d c a := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [and_comm (a := b i a = true),hd (F i a) (F i c)]

theorem observedLoss_two_path (b : I → X → Bool) (F : I → X → L)
    (d : L → L → ℝ) (h0 : ∀ x y, 0 ≤ d x y)
    (hs : ∀ x y, d x y = d y x)
    (ht : ∀ x y z, d x z ≤ 2 * (d x y + d z y)) (a c e : X) :
    (∑ i, if b i a = true ∧ b i c = true ∧ b i e = true
      then d (F i a) (F i e) else 0) ≤
      2 * (mismatch b F d a c + mismatch b F d c e) := by
  simp only [mismatch, observedLoss, ← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases ha : b i a = true <;> by_cases hc : b i c = true <;>
    by_cases he : b i e = true <;> simp [ha,hc,he,h0]
  simpa only [hs (F i e) (F i c)] using ht (F i a) (F i c) (F i e)

theorem observedLoss_three_path (b : I → X → Bool) (F : I → X → L)
    (d : L → L → ℝ) (h0 : ∀ x y, 0 ≤ d x y)
    (hs : ∀ x y, d x y = d y x)
    (ht : ∀ x y z, d x z ≤ 2 * (d x y + d z y)) (a c e s : X) :
    (∑ i, if b i a = true ∧ b i c = true ∧ b i e = true ∧ b i s = true
      then d (F i a) (F i s) else 0) ≤
      4 * (mismatch b F d a c + mismatch b F d c e + mismatch b F d e s) := by
  simp only [mismatch, observedLoss, ← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases ha : b i a = true <;> by_cases hc : b i c = true <;>
    by_cases he : b i e = true <;> by_cases hss : b i s = true <;>
    simp [ha,hc,he,hss,h0,add_nonneg]
  have h1 := ht (F i a) (F i c) (F i s)
  have h2 := ht (F i s) (F i e) (F i c)
  rw [hs (F i s) (F i e)] at h2
  linarith [h0 (F i a) (F i c)]

#print axioms observedLoss_two_path
#print axioms observedLoss_three_path
end VoteMismatchGeometry
end Green17
