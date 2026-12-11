module
public import Green17.VoteBridgeDiscrepancy
public import Green17.VoteMismatchGeometry

/-! Unconditional two- and three-edge vote discrepancy bounds. -/
public section
open scoped BigOperators
namespace Green17
namespace VoteBridge
open Classical VoteMismatchGeometry

abbrev Word (n : ℕ) := Fin n → Bool

@[expose] def endpointMask {n : ℕ} (x y : Word n) : Finset (Fin n) :=
  Finset.univ.filter fun i => x i = true ∧ y i = true

theorem mem_endpointMask {n : ℕ} (x y : Word n) (i : Fin n) :
    i ∈ endpointMask x y ↔ x i = true ∧ y i = true := by simp [endpointMask]

variable {n : ℕ} {L : Type*}

@[expose] noncomputable def endpointWeight (F : Fin n → Word n → L)
    (d : L → L → ℝ) (x y : Word n) (i : endpointMask x y) : ℝ :=
  d (F i.val x) (F i.val y)

theorem full_endpointWeight_eq (F : Fin n → Word n → L) (d : L → L → ℝ) (x y : Word n) :
    (∑ i : endpointMask x y, endpointWeight F d x y i) =
      mismatch (fun i (a : Word n) => a i) F d x y := by
  unfold endpointWeight mismatch observedLoss
  rw [Finset.sum_coe_sort (endpointMask x y) (fun i => d (F i x) (F i y)),
    endpointMask, Finset.sum_filter]

theorem observed_endpointWeight_eq {S : Type*} [DecidableEq S]
    (F : Fin n → Word n → L) (d : L → L → ℝ) (x y : Word n)
    (a : Fin n → S) (u : S) :
    (∑ i : endpointMask x y, endpointWeight F d x y i * realBit (seen (endpointMask x y) u a i)) =
      ∑ i : Fin n, if x i = true ∧ a i = u ∧ y i = true then d (F i x) (F i y) else 0 := by
  unfold endpointWeight seen realBit
  rw [Finset.sum_coe_sort (endpointMask x y) (fun i => d (F i x) (F i y) *
    (if decide (a i = u) = true then 1 else 0)), endpointMask, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hx : x i = true <;> by_cases hy : y i = true <;> by_cases ha : a i = u <;>
    simp [hx, hy, ha]

@[expose] noncomputable def twoVoteLoss (K : Word n → Word n → ℝ) (E : Word n → Word n → Prop)
    (D : Word n → Word n → ℝ) (a : Word n) : ℝ :=
  ∑ x : Word n, ∑ y : Word n, if E a x ∧ E a y then K a x * K a y * D x y else 0

@[expose] noncomputable def threeVoteLoss (K : Word n → Word n → ℝ) (E : Word n → Word n → Prop)
    (D : Word n → Word n → ℝ) (q : Word n × Word n) : ℝ :=
  ∑ x : Word n, ∑ y : Word n, if E q.1 x ∧ E q.1 q.2 ∧ E q.2 y then
    K q.1 x * K q.2 y * D x y else 0

theorem twoVoteLoss_nonneg (K : Word n → Word n → ℝ) (E : Word n → Word n → Prop)
    (D : Word n → Word n → ℝ) (hK : ∀ x y, 0 ≤ K x y) (hD : ∀ x y, 0 ≤ D x y) (a : Word n) :
    0 ≤ twoVoteLoss K E D a := by
  unfold twoVoteLoss
  apply Finset.sum_nonneg
  intro x _
  apply Finset.sum_nonneg
  intro y _
  split
  · exact mul_nonneg (mul_nonneg (hK _ _) (hK _ _)) (hD _ _)
  · rfl

theorem threeVoteLoss_nonneg (K : Word n → Word n → ℝ) (E : Word n → Word n → Prop)
    (D : Word n → Word n → ℝ) (hK : ∀ x y, 0 ≤ K x y) (hD : ∀ x y, 0 ≤ D x y)
    (q : Word n × Word n) : 0 ≤ threeVoteLoss K E D q := by
  unfold threeVoteLoss
  apply Finset.sum_nonneg
  intro x _
  apply Finset.sum_nonneg
  intro y _
  split
  · exact mul_nonneg (mul_nonneg (hK _ _) (hK _ _)) (hD _ _)
  · rfl


theorem twoVoteLoss_global (p ℓ M T : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ < 1) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (F : Fin n → Word n → L) (d : L → L → ℝ) (E : Word n → Word n → Prop)
    (h0 : ∀ v z, 0 ≤ d v z) (hM' : ∀ v z, d v z ≤ M)
    (hs : ∀ v z, d v z = d z v)
    (ht : ∀ v z q, d v q ≤ 2 * (d v z + d q z))
    (hE : ∀ a x, E a x → mismatch (fun i (b : Word n) => b i) F d a x ≤ T) :
    let K := tensorWordNoise (bitNoiseKernel p ℓ) (n := n)
    let D := mismatch (fun i (b : Word n) => b i) F d
    let γ := localCond (localTwo p ℓ) true true true
    (∑ a : Word n, bernoulliWordMass p a * twoVoteLoss K E D a) ≤
      2*(4*T)/γ + 4*M/γ := by
  dsimp only
  let K := tensorWordNoise (bitNoiseKernel p ℓ) (n := n)
  let D := mismatch (fun i (b : Word n) => b i) F d
  let P := bernoulliWordMass p (I := Fin n)
  let G (e : Word n × Word n) (a : Word n) := E a e.1 ∧ E a e.2
  have hP (a : Word n) : 0 ≤ P a := by
    apply Finset.prod_nonneg
    intro i _
    cases a i <;> simp [bernoulliBitMass, hp.le, hp1.le]
  have H := avg_raw_endpoint_discrepancy_le (localTwo p ℓ) (localTwo_pos p ℓ hp hp1 hℓ hℓ1)
    (Prod.fst : Word n × Word n → Word n) Prod.snd (fun e => endpointMask e.1 e.2)
    true (fun e => endpointWeight F d e.1 e.2) (fun e => P e.1) M (4*T) G
    (fun e i h => (mem_endpointMask e.1 e.2 i).mp h) (fun e => hP e.1) (by
      simp only [wordRaw_two_endpoint]
      exact (bernoulli_endpoint_total p (ℓ^2) n).le)
    hM (by positivity) (fun e i => ⟨h0 _ _,hM' _ _⟩)
    (fun e a h => by
      rw [observed_endpointWeight_eq]
      have H₁ := observedLoss_two_path (fun i (b : Word n) => b i) F d h0 hs ht e.1 a e.2
      have hx : D e.1 a ≤ T := by
        rw [show D e.1 a = D a e.1 from mismatch_symm _ _ _ hs _ _]
        exact hE a e.1 h.1
      have hy : D a e.2 ≤ T := hE a e.2 h.2
      exact H₁.trans (show 2 * (D e.1 a + D a e.2) ≤ 4*T by linarith))
  simp only [full_endpointWeight_eq, wordRaw_two] at H
  rw [Fintype.sum_prod_type] at H
  refine le_trans ?_ H
  apply le_of_eq
  unfold twoVoteLoss
  simp_rw [Finset.mul_sum]
  calc
    _ = ∑ x : Word n, ∑ a : Word n, ∑ y : Word n,
      P a * (if E a x ∧ E a y then K a x * K a y * D x y else 0) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro a _
      change P a * (if E a x ∧ E a y then K a x * K a y * D x y else 0) =
        P x * D x y * (if E a x ∧ E a y then K x a * K a y else 0)
      by_cases h : E a x ∧ E a y
      · rw [ite_eq_left h, ite_eq_left h]
        have hbal : P a * K a x = P x * K x a := biasedWord_detailed_balance p ℓ a x
        calc
          _ = (P a * K a x) * (K a y * D x y) := by ring
          _ = _ := by rw [hbal]; ring
      · simp [h]

#print axioms twoVoteLoss_global


theorem threeVoteLoss_global (p ℓ M T : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ < 1) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (F : Fin n → Word n → L) (d : L → L → ℝ) (E : Word n → Word n → Prop)
    (h0 : ∀ v z, 0 ≤ d v z) (hM' : ∀ v z, d v z ≤ M)
    (hs : ∀ v z, d v z = d z v)
    (ht : ∀ v z q, d v q ≤ 2 * (d v z + d q z))
    (hE : ∀ a x, E a x → mismatch (fun i (b : Word n) => b i) F d a x ≤ T) :
    let K := tensorWordNoise (bitNoiseKernel p ℓ) (n := n)
    let D := mismatch (fun i (b : Word n) => b i) F d
    let γ := localCond (localThree p ℓ) true (true,true) true
    (∑ q : Word n × Word n, VoteGoodEdges.edgeMass (bernoulliWordMass p) K q *
      threeVoteLoss K E D q) ≤ 2*(12*T)/γ + 4*M/γ := by
  dsimp only
  let K := tensorWordNoise (bitNoiseKernel p ℓ) (n := n)
  let D := mismatch (fun i (b : Word n) => b i) F d
  let P := bernoulliWordMass p (I := Fin n)
  let G (e : Word n × Word n) (z : Fin n → Bool × Bool) :=
    let a := fun i => (z i).1
    let c := fun i => (z i).2
    E a e.1 ∧ E a c ∧ E c e.2
  have hP (a : Word n) : 0 ≤ P a := by
    apply Finset.prod_nonneg
    intro i _
    cases a i <;> simp [bernoulliBitMass, hp.le, hp1.le]
  have H := avg_raw_endpoint_discrepancy_le (localThree p ℓ) (localThree_pos p ℓ hp hp1 hℓ hℓ1)
    (Prod.fst : Word n × Word n → Word n) Prod.snd (fun e => endpointMask e.1 e.2)
    (true,true) (fun e => endpointWeight F d e.1 e.2) (fun e => P e.1) M (12*T) G
    (fun e i h => (mem_endpointMask e.1 e.2 i).mp h) (fun e => hP e.1) (by
      simp only [wordRaw_three_endpoint]
      exact (bernoulli_endpoint_total p (ℓ^3) n).le)
    hM (by positivity) (fun e i => ⟨h0 _ _,hM' _ _⟩)
    (fun e z h => by
      rw [observed_endpointWeight_eq]
      let a : Word n := fun i => (z i).1
      let c : Word n := fun i => (z i).2
      have H₁ := observedLoss_three_path (fun i (b : Word n) => b i) F d h0 hs ht e.1 a c e.2
      have hx : D e.1 a ≤ T := by
        rw [show D e.1 a = D a e.1 from mismatch_symm _ _ _ hs _ _]
        exact hE a e.1 h.1
      have hc : D a c ≤ T := hE a c h.2.1
      have hy : D c e.2 ≤ T := hE c e.2 h.2.2
      have heq : (∑ i : Fin n, if e.1 i = true ∧ z i = (true,true) ∧ e.2 i = true
        then d (F i e.1) (F i e.2) else 0) =
        ∑ i : Fin n, if e.1 i = true ∧ a i = true ∧ c i = true ∧ e.2 i = true
        then d (F i e.1) (F i e.2) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        simp [a,c,Prod.ext_iff,and_assoc]
      rw [heq]
      exact H₁.trans (show 4 * (D e.1 a + D a c + D c e.2) ≤ 12*T by linarith))
  simp only [full_endpointWeight_eq, wordRaw_three] at H
  refine le_trans ?_ H
  apply le_of_eq
  unfold threeVoteLoss
  simp_rw [Finset.mul_sum]
  have hPair :
      (∑ q : Word n × Word n, ∑ x : Word n, ∑ y : Word n,
        (P q.1 * K q.1 q.2) *
        (if E q.1 x ∧ E q.1 q.2 ∧ E q.2 y then K q.1 x * K q.2 y * D x y else 0)) =
      ∑ q : Word n × Word n, ∑ e : Word n × Word n,
        (P q.1 * K q.1 q.2) *
        (if E q.1 e.1 ∧ E q.1 q.2 ∧ E q.2 e.2 then K q.1 e.1 * K q.2 e.2 * D e.1 e.2 else 0) := by
    apply Finset.sum_congr rfl
    intro q _
    rw [Fintype.sum_prod_type]
  change (∑ q : Word n × Word n, ∑ x : Word n, ∑ y : Word n,
    (P q.1 * K q.1 q.2) *
    (if E q.1 x ∧ E q.1 q.2 ∧ E q.2 y then K q.1 x * K q.2 y * D x y else 0)) = _
  rw [hPair, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  let zip := (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Bool) (fun _ => Bool)).symm
  refine Fintype.sum_equiv zip _ _ ?_
  intro q
  change (P q.1 * K q.1 q.2) *
      (if E q.1 e.1 ∧ E q.1 q.2 ∧ E q.2 e.2 then K q.1 e.1 * K q.2 e.2 * D e.1 e.2 else 0) =
    P e.1 * D e.1 e.2 *
      (if E q.1 e.1 ∧ E q.1 q.2 ∧ E q.2 e.2 then K e.1 q.1 * K q.1 q.2 * K q.2 e.2 else 0)
  by_cases h : E q.1 e.1 ∧ E q.1 q.2 ∧ E q.2 e.2
  · rw [ite_eq_left h, ite_eq_left h]
    have hbal : P q.1 * K q.1 e.1 = P e.1 * K e.1 q.1 :=
      biasedWord_detailed_balance p ℓ q.1 e.1
    calc
      _ = (P q.1 * K q.1 e.1) * (K q.1 q.2 * K q.2 e.2 * D e.1 e.2) := by ring
      _ = _ := by rw [hbal]; ring
  · simp [h]

#print axioms threeVoteLoss_global


/-- Feed the exact global loss bounds into finite good-edge selection. -/
theorem biased_vote_select_good_edges (p ℓ M T ε : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ < 1) (hM : 0 ≤ M) (hT : 0 ≤ T) (hε : 0 < ε)
    (F : Fin n → Word n → L) (d : L → L → ℝ) (E : Word n → Word n → Prop)
    (h0 : ∀ v z, 0 ≤ d v z) (hM' : ∀ v z, d v z ≤ M)
    (hs : ∀ v z, d v z = d z v)
    (ht : ∀ v z q, d v q ≤ 2 * (d v z + d q z))
    (hE : ∀ a x, E a x → mismatch (fun i (b : Word n) => b i) F d a x ≤ T)
    (hSym : ∀ a x, E a x ↔ E x a)
    (hcons : ε ≤ finitePairEventMass
      (VoteGoodEdges.edgeMass (bernoulliWordMass p) (tensorWordNoise (bitNoiseKernel p ℓ)))
      (fun q => E q.1 q.2)) :
    let K := tensorWordNoise (bitNoiseKernel p ℓ) (n := n)
    let D := mismatch (fun i (b : Word n) => b i) F d
    let U := twoVoteLoss K E D
    let V := threeVoteLoss K E D
    let γ₂ := localCond (localTwo p ℓ) true true true
    let γ₃ := localCond (localThree p ℓ) true (true,true) true
    let B₂ := 2*(4*T)/γ₂ + 4*M/γ₂
    let B₃ := 2*(12*T)/γ₃ + 4*M/γ₃
    let a := ε / 8
    let T₂ := (B₂+1)/a
    let T₃ := (B₃+1)/a
    let G := fun x => a ≤ VoteGoodEdges.degree K E x ∧ U x ≤ T₂
    (3*ε)/8 ≤ finitePairEventMass (VoteGoodEdges.edgeMass (bernoulliWordMass p) K)
      (fun q => E q.1 q.2 ∧ G q.1 ∧ G q.2 ∧ V q ≤ T₃) := by
  dsimp only
  let K := tensorWordNoise (bitNoiseKernel p ℓ) (n := n)
  let D := mismatch (fun i (b : Word n) => b i) F d
  let P := bernoulliWordMass p (I := Fin n)
  have hP (a : Word n) : 0 ≤ P a := by
    apply Finset.prod_nonneg
    intro i _
    cases a i <;> simp [bernoulliBitMass, hp.le, hp1.le]
  have hK (a x : Word n) : 0 ≤ K a x := by
    apply Finset.prod_nonneg
    intro i _
    exact (biasedBit_kernel_pos p ℓ hp hp1 hℓ hℓ1 _ _).le
  have hD (a x : Word n) : 0 ≤ D a x := mismatch_nonneg _ _ _ h0 a x
  have h₂ := localTwo_on_pos p ℓ hp hp1 hℓ hℓ1
  have h₃ := localThree_on_pos p ℓ hp hp1 hℓ hℓ1
  exact VoteGoodEdges.select_good_edges P K E (twoVoteLoss K E D) (threeVoteLoss K E D) ε _ _
    hε (by positivity) (by positivity) hP (bernoulliWordMass_total p) hK
    (biasedWord_kernel_total p ℓ) (biasedWord_detailed_balance p ℓ) hSym
    (twoVoteLoss_nonneg K E D hK hD) (threeVoteLoss_nonneg K E D hK hD)
    (twoVoteLoss_global p ℓ M T hp hp1 hℓ hℓ1 hM hT F d E h0 hM' hs ht hE)
    (threeVoteLoss_global p ℓ M T hp hp1 hℓ hℓ1 hM hT F d E h0 hM' hs ht hE)
    hcons

#print axioms biased_vote_select_good_edges

end VoteBridge
end Green17

