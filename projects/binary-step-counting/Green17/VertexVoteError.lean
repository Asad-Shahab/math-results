module
public import Green17.VoteMismatchGeometry

/-! Local and averaged vote error at any finite neighborhood with independent
coordinate moments before conditioning. -/
public section
open scoped BigOperators
namespace Green17
namespace VertexVoteError
open Classical VotingBessel FiniteVote VoteMismatchGeometry
variable {X I L : Type*} [Fintype X] [Nonempty X] [Fintype I]

@[expose] noncomputable def maskedVoteError (w : X → ℝ) (b : I → X → Bool)
    (E : X → Prop) (F : I → X → L) (d : L → L → ℝ) (a : X) :=
  observedLoss b d (fun i => F i a) (vote w b E F d) a a

omit [Fintype X] [Nonempty X] in
theorem reveal_match (b : I → X → Bool) (F : I → X → L) (d : L → L → ℝ) (a c : X) :
    (∑ i ∈ Finset.univ.filter (fun i => b i a = true), bit b i c * d (F i a) (F i c)) =
      mismatch b F d a c := by
  unfold mismatch observedLoss
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  cases ha : b i a <;> cases hc : b i c <;> simp [bit,hc]

theorem maskedVoteError_eq (w : X → ℝ) (b : I → X → Bool)
    (E : X → Prop) (F : I → X → L) (d : L → L → ℝ) (a : X) :
    maskedVoteError w b E F d a =
      ∑ i ∈ Finset.univ.filter (fun i => b i a = true), d (F i a) (vote w b E F d i) := by
  unfold maskedVoteError observedLoss
  simp only [and_self,Finset.sum_filter]

theorem vote_error_le_scaled
    (w : X → ℝ) (b : I → X → Bool) (E : X → Prop) (F : I → X → L) (d : L → L → ℝ)
    (p : I → ℝ) (p₀ M : ℝ) (a : X) (hw : ∀ x, 0 ≤ w x) (hw₁ : ∑ x, w x = 1)
    (hd : 0 < avg w (indicator E)) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (hp₀ : 0 < p₀) (hlow : ∀ i, p₀ ≤ p i)
    (hm : ∀ i, avg w (bit b i) = p i)
    (hi : ∀ i j, i ≠ j → avg w (fun x => bit b i x * bit b j x) = p i * p j)
    (hM : 0 ≤ M) (hb : ∀ x y, 0 ≤ d x y ∧ d x y ≤ M)
    (ht : ∀ x y z, d x z ≤ 2 * (d x y + d z y)) :
    let deg := avg w (indicator E)
    let C := avg w (fun x => indicator E x * mismatch b F d a x)
    maskedVoteError w b E F d a ≤ (8*C + 4*M) / (p₀*deg) := by
  dsimp only
  let deg := avg w (indicator E)
  let C := avg w (fun x => indicator E x * mismatch b F d a x)
  let S := Finset.univ.filter (fun i => b i a = true)
  have hH : avg w (fun x => indicator E x * ∑ i ∈ S, bit b i x * d (F i a) (F i x))
      ≤ deg * (C / deg) := by
    simp only [S,reveal_match]
    change C ≤ deg * (C / deg)
    field_simp [show deg ≠ 0 from hd.ne']
    rfl
  rw [maskedVoteError_eq]
  apply (restricted_vote_loss w b E F d a S p p₀ M (C/deg)
    hw hw₁ hd hp hp₀ hlow hm hi hM hb ht hH).trans
  change (4 * (C/deg)) / (p₀ / 2) + (4 * (1 / deg - 1) / p₀) * M ≤
    (8*C + 4*M) / (p₀*deg)
  have hpd : 0 < p₀ * deg := mul_pos hp₀ hd
  have hident : (4 * (C/deg)) / (p₀ / 2) + (4 * (1 / deg - 1) / p₀) * M =
      (8*C + 4*M)/(p₀*deg) - 4*M/p₀ := by
    field_simp [hp₀.ne', show deg ≠ 0 from hd.ne']
    ring
  rw [hident]
  exact sub_le_self _ (by positivity)

theorem average_vote_error_le
    (w : X → ℝ) (b : I → X → Bool) (E : X → Prop) (F : I → X → L) (d : L → L → ℝ)
    (p₀ M : ℝ) (hw : ∀ x, 0 ≤ w x) (_hd : 0 < avg w (indicator E))
    (_hp₀ : 0 < p₀)
    (hpoint : ∀ a, maskedVoteError w b E F d a ≤
      (8 * avg w (fun x => indicator E x * mismatch b F d a x) + 4*M) /
        (p₀ * avg w (indicator E))) :
    let deg := avg w (indicator E)
    let U := avg w (fun a => indicator E a * avg w (fun x => indicator E x * mismatch b F d a x))
    avg w (fun a => indicator E a * maskedVoteError w b E F d a) ≤
      (8*U+4*M*deg)/(p₀*deg) := by
  dsimp only
  let deg := avg w (indicator E)
  let den := p₀*deg
  let f (a : X) := avg w (fun x => indicator E x * mismatch b F d a x)
  refine (avg_mono w _ _ hw (fun a => mul_le_mul_of_nonneg_left (hpoint a) ?_)).trans_eq ?_
  · by_cases ha : E a <;> simp [indicator,ha]
  · change avg w (fun a => indicator E a * ((8*f a+4*M)/den)) =
      (8 * avg w (fun a => indicator E a * f a) + 4*M*deg) / den
    calc
      _ = avg w (fun a => (8*(indicator E a*f a)+4*M*indicator E a)*den⁻¹) := by
        apply avg_congr
        intro a
        rw [div_eq_mul_inv]
        ring
      _ = _ := by
        rw [avg_mul_const,avg_add,avg_const_mul,avg_const_mul]
        rfl

#print axioms vote_error_le_scaled
#print axioms average_vote_error_le
end VertexVoteError
end Green17
