module
public import Green17.FourthPhaseMoment
public import Green17.SwapCoordinates
public import Green17.SwapProjection

public section
open scoped BigOperators
namespace Green17

/-- The random-phase linear combination; coefficients may be absorbed in `h`. -/
@[expose] noncomputable def phaseMix {ι X : Type*} [Fintype ι]
    (h : ι → X → ℂ) (ω : ι → Fin 4) (x : X) : ℂ :=
  ∑ i, fourthPhase (ω i) * h i x

theorem phaseMix_fourPoint_expand {ι X : Type*} [Fintype ι]
    (h : ι → X → ℂ) (ω : ι → Fin 4) (a b c d : X) :
    phaseMix h ω a * phaseMix h ω b * star (phaseMix h ω c * phaseMix h ω d) =
      ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
        (h i a * h j b * star (h k c * h l d)) *
          (fourthPhase (ω i) * fourthPhase (ω j) * star (fourthPhase (ω k) * fourthPhase (ω l))) := by
  have expand (f g u v : ι → ℂ) :
      (∑ i, f i) * (∑ j, g j) * ((∑ k, u k) * (∑ l, v l)) =
        ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, (f i * (g j * (u k * v l))) := by
    simp only [mul_assoc]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  have hm : star (phaseMix h ω c * phaseMix h ω d) =
      (∑ k : ι, star (fourthPhase (ω k) * h k c)) *
        (∑ l : ι, star (fourthPhase (ω l) * h l d)) := by
    simp [phaseMix, mul_comm]
  rw [hm]
  unfold phaseMix
  rw [expand]
  apply Finset.sum_congr rfl fun i _ => ?_
  apply Finset.sum_congr rfl fun j _ => ?_
  apply Finset.sum_congr rfl fun k _ => ?_
  apply Finset.sum_congr rfl fun l _ => ?_
  simp only [star_mul']
  ring


theorem swapJointMean_sum_phase {I S T : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    [Fintype T] (W : ((I → S) × (I → S)) → ℂ)
    (F : T → ((I → S) × (I → S)) → ((I → S) × (I → S)) → ℂ) :
    swapJointMean W (fun p q => ∑ t, F t p q) = ∑ t, swapJointMean W (F t) := by
  simp only [swapJointMean, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset ((I → S) × (I → S))))
    (t := (Finset.univ : Finset T))]
  rw [Finset.sum_comm]

theorem swapJointMean_mul_right_phase {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (W : ((I → S) × (I → S)) → ℂ)
    (F : ((I → S) × (I → S)) → ((I → S) × (I → S)) → ℂ) (c : ℂ) :
    swapJointMean W (fun p q => F p q * c) = swapJointMean W F * c := by
  simp only [swapJointMean, ← mul_assoc, ← Finset.sum_mul]
  ring

theorem wordSwapFour_phaseMix_expand {I S ι : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    [Fintype ι] (w : I → S → ℝ) (h : ι → (I → S) → ℂ) (ω : ι → Fin 4) :
    wordSwapFour w (phaseMix h ω) (phaseMix h ω) (phaseMix h ω) (phaseMix h ω) =
      ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
        wordSwapFour w (h i) (h j) (h k) (h l) *
          (fourthPhase (ω i) * fourthPhase (ω j) * star (fourthPhase (ω k) * fourthPhase (ω l))) := by
  simp_rw [wordSwapFour_eq_swapJointMean, phaseMix_fourPoint_expand,
    swapJointMean_sum_phase, swapJointMean_mul_right_phase]

theorem wordSwapEnergy_phaseMix_expected {I S ι : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    [Fintype ι] [DecidableEq ι] (w : I → S → ℝ) (h : ι → (I → S) → ℂ) :
    fourthPhaseExpect (fun ω => (wordSwapEnergy w (phaseMix h ω) (phaseMix h ω) : ℂ)) =
      ∑ i : ι, ∑ j : ι, (wordSwapFour w (h i) (h j) (h i) (h j) +
        if i = j then 0 else wordSwapFour w (h i) (h j) (h j) (h i)) := by
  simp_rw [← wordSwapFour_repeated, wordSwapFour_phaseMix_expand]
  exact fourthPhase_weightedPairs _

#print axioms wordSwapEnergy_phaseMix_expected

theorem wordSwapFour_conjugate_exchange_phase {I S : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] (w : I → S → ℝ) (a b c d : (I → S) → ℂ) :
    wordSwapFour w a b d c = wordSwapFour w a b c d := by
  unfold wordSwapFour
  apply Finset.sum_congr rfl
  intro p _
  have e := swapAverage_precompose_exchangePair (fun q => c q.1 * d q.2) Finset.univ p
  simp only [exchangePair_univ, Prod.fst_swap, Prod.snd_swap] at e
  have e' : swapAverage (fun q => d q.1 * c q.2) p = swapAverage (fun q => c q.1 * d q.2) p := by
    simpa only [mul_comm] using e
  rw [e']

theorem wordSwapFour_first_exchange_phase {I S : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] (w : I → S → ℝ) (a b c d : (I → S) → ℂ) :
    wordSwapFour w b a c d = wordSwapFour w a b c d := by
  unfold wordSwapFour
  apply Fintype.sum_equiv (Equiv.prodComm (I → S) (I → S))
  intro p
  have e := swapAverage_exchangePair (fun q => c q.1 * d q.2) Finset.univ p
  simp only [exchangePair_univ] at e
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, e]
  ring

/-- Exact random-phase swap expectation with the sum over ordered off-diagonal pairs. -/
theorem wordSwapEnergy_phaseMix_ordered {I S ι : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    [Fintype ι] [DecidableEq ι] (w : I → S → ℝ) (h : ι → (I → S) → ℂ) :
    fourthPhaseExpect (fun ω => (wordSwapEnergy w (phaseMix h ω) (phaseMix h ω) : ℂ)) =
      (∑ i, wordSwapFour w (h i) (h i) (h i) (h i)) +
      2 * (∑ i, ∑ j, if i = j then 0 else wordSwapFour w (h i) (h j) (h i) (h j)) := by
  simp_rw [← wordSwapFour_repeated, wordSwapFour_phaseMix_expand]
  exact fourthPhase_weightedPairs_symmetric _ fun i j =>
    wordSwapFour_conjugate_exchange_phase w (h i) (h j) (h i) (h j)

#print axioms wordSwapEnergy_phaseMix_ordered

theorem orderedPairs_twice_lt_phase {ι : Type*} [Fintype ι] [LinearOrder ι]
    (K : ι → ι → ℂ) (symm : ∀ i j, K j i = K i j) :
    (∑ i, ∑ j, if i = j then 0 else K i j) =
      2 * (∑ i, ∑ j, if i < j then K i j else 0) := by
  have split (i j : ι) : (if i = j then 0 else K i j) =
      (if i < j then K i j else 0) + (if j < i then K i j else 0) := by
    rcases lt_trichotomy i j with a | rfl | b
    · simp [a, a.ne, not_lt_of_ge a.le]
    · simp
    · simp [b, b.ne.symm, not_lt_of_ge b.le]
  simp_rw [split, Finset.sum_add_distrib]
  have he : (∑ i, ∑ j, if j < i then K i j else 0) =
      ∑ i, ∑ j, if i < j then K i j else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl fun i _ => ?_
    apply Finset.sum_congr rfl fun j _ => ?_
    rw [symm i j]
  rw [he]
  ring

/-- The BKLM VI §5.1.3 fourth-moment expansion, with the summation over i<j. -/
theorem wordSwapEnergy_phaseMix_lt {I S ι : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    [Fintype ι] [LinearOrder ι] (w : I → S → ℝ) (h : ι → (I → S) → ℂ) :
    fourthPhaseExpect (fun ω => (wordSwapEnergy w (phaseMix h ω) (phaseMix h ω) : ℂ)) =
      (∑ i, wordSwapFour w (h i) (h i) (h i) (h i)) +
      4 * (∑ i, ∑ j, if i < j then wordSwapFour w (h i) (h j) (h i) (h j) else 0) := by
  rw [wordSwapEnergy_phaseMix_ordered]
  rw [orderedPairs_twice_lt_phase]
  · ring
  · intro i j
    exact (wordSwapFour_first_exchange_phase w (h i) (h j) (h j) (h i)).trans
      (wordSwapFour_conjugate_exchange_phase w (h i) (h j) (h i) (h j))

#print axioms wordSwapEnergy_phaseMix_lt

theorem wordSwapFour_scale_phase {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (a b c d : (I → S) → ℂ) (α β γ δ : ℂ) :
    wordSwapFour w (fun x => α * a x) (fun x => β * b x)
        (fun x => γ * c x) (fun x => δ * d x) =
      wordSwapFour w a b c d * (α * β * star (γ * δ)) := by
  simp only [wordSwapFour_eq_swapJointMean]
  rw [← swapJointMean_mul_right_phase]
  congr 1
  funext p q
  simp only [star_mul']
  ring

/-- Coefficients explicit in the fourth-phase mixture, without assuming their reality. -/
theorem wordSwapEnergy_phaseMix_coeff_lt {I S ι : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    [Fintype ι] [LinearOrder ι] (w : I → S → ℝ) (h : ι → (I → S) → ℂ) (u : ι → ℂ) :
    fourthPhaseExpect (fun ω => (wordSwapEnergy w
      (phaseMix (fun i x => u i * h i x) ω) (phaseMix (fun i x => u i * h i x) ω) : ℂ)) =
      (∑ i, wordSwapFour w (h i) (h i) (h i) (h i) * (u i * u i * star (u i * u i))) +
      4 * (∑ i, ∑ j, if i < j then wordSwapFour w (h i) (h j) (h i) (h j) *
        (u i * u j * star (u i * u j)) else 0) := by
  rw [wordSwapEnergy_phaseMix_lt]
  simp only [wordSwapFour_scale_phase]

#print axioms wordSwapFour_first_exchange_phase
#print axioms wordSwapEnergy_phaseMix_coeff_lt
end Green17
