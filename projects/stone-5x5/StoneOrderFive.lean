import BorderMinors
import FourStructure

namespace StoneFive.Pivots
open scoped Matrix BigOperators

private def join4 (z : Fin 4→ℝ) (s : ℝ) : V := ![z 0,z 1,z 2,z 3,s]

private theorem nn_join (z : Fin 4→ℝ) (s : ℝ) :
    NN (join4 z s) ↔ (∀ i,0≤z i) ∧ 0≤s := by
  simp [NN,join4,Fin.forall_fin_succ]; tauto

private theorem cp_join (z w : Fin 4→ℝ) (s t : ℝ) :
    Compl (join4 z s) (join4 w t) ↔ (∀ i,z i*w i=0) ∧ s*t=0 := by
  simp only [Compl,join4,Fin.forall_fin_succ]
  simp; tauto

private theorem slack_join (c d q z : Fin 4→ℝ) (a t s : ℝ) :
    borderMat (fun _ => 1) c d a *ᵥ join4 z s + join4 q t =
      join4 (StoneCycle.W c z s q) (StoneCycle.T d z a s t) := by
  funext i
  fin_cases i <;> simp [borderMat,join4,Fin.sum_univ_succ,
    StoneCycle.W,StoneCycle.T] <;> ring

/-- Every positive unit four-cycle with one arbitrary real border fails the
joint hypotheses, by its explicitly feasible and unsolvable right-hand side. -/
theorem positive_case (c d : Fin 4→ℝ) (a : ℝ) (he : E0f (borderMat (fun _ => 1) c d a))
    (hq : Q0 (borderMat (fun _ => 1) c d a)) : False := by
  have neg : minor (borderMat (fun _ => 1) c d a) firstFour < 0 := by
    rw [border_core_det]; norm_num
  have tzero (i : Fin 4) : c (i+1)*d i=0 := by
    simpa only [one_mul] using border_triples (fun _ => 1) c d a he hq neg i
  obtain ⟨q,t,⟨z,s,hz,hs,hw,ht⟩,no⟩ := StoneCycle.one_extension_not_Q0 c d a
    (diag_nonneg (he _ _ (empty_pivot _)) 4)
    (fun i => (tzero i).ge) (fun i => by rw [neg_mul,tzero]; simp)
  have F : ∃ u,NN u ∧ NN (borderMat (fun _ => 1) c d a *ᵥ u+join4 q t) :=
    ⟨join4 z s,(nn_join _ _).2 ⟨hz,hs⟩,by rw [slack_join]; exact (nn_join _ _).2 ⟨hw,ht⟩⟩
  obtain ⟨x,hx,hy,hc⟩ := hq _ F
  let v : Fin 4→ℝ := fun i => x i.castSucc
  have unpack : x = join4 v (x 4) := by funext i; fin_cases i <;> rfl
  conv at hx => arg 1; rw [unpack]
  have hy' : NN (join4 (StoneCycle.W c v (x 4) q) (StoneCycle.T d v a (x 4) t)) := by
    rw [←slack_join,←unpack]; exact hy
  have hc' : Compl (join4 v (x 4)) (join4 (StoneCycle.W c v (x 4) q) (StoneCycle.T d v a (x 4) t)) := by
    rw [←slack_join,←unpack]; exact hc
  exact no ⟨v,x 4,((nn_join _ _).1 hx).1,((nn_join _ _).1 hx).2,((nn_join _ _).1 hy').1,
    ((nn_join _ _).1 hy').2,((cp_join _ _ _ _).1 hc').1,((cp_join _ _ _ _).1 hc').2⟩

/-- Stone's conjecture for every real matrix of order five. -/
theorem stone_order_five (A : Matrix (Fin 5) (Fin 5) ℝ) (he : E0f A) (hq : Q0 A) : P0 A := by
  by_contra hn
  obtain ⟨_,B,C,_,be,bq,ng,sz,pr,_⟩ := reduce_to_four A he hq hn
  obtain ⟨D,b,de,dq,kind,shape⟩ := four_normal_form B C sz ng pr be bq
  let c : Fin 4→ℝ := fun i => D i.castSucc 4
  let d : Fin 4→ℝ := fun i => D 4 i.castSucc
  let a := D 4 4
  have rep : D = borderMat b c d a := border_representation D b shape
  rw [rep] at de dq
  rcases kind with allp | rfl
  · have eqn : b = fun _ => 1 := funext allp
    rw [eqn] at de dq
    exact positive_case c d a de dq
  · let u : StoneFive.V := ⟨c 0,c 1,c 2,c 3⟩
    let v : StoneFive.V := ⟨d 0,d 1,d 2,d 3⟩
    have eqn : borderMat altWeight c d a = StoneFive.mat u v a := rfl
    rw [eqn] at de dq
    exact alternating_case u v a de dq

/-- The same result with both class hypotheses expanded. The empty pivot is
included, and the LCP implication quantifies over every real right-hand side. -/
theorem stone_order_five_explicit (A : Matrix (Fin 5) (Fin 5) ℝ)
    (he : ∀ S : Finset (Fin 5), minor A S ≠ 0 →
      ∀ x : Fin 5→ℝ, (∀ i, 0 ≤ x i) → x ≠ 0 →
        ∃ i, 0 < x i ∧ 0 ≤ (ppt A S *ᵥ x) i)
    (hq : ∀ q : Fin 5→ℝ,
      (∃ x : Fin 5→ℝ, (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ (A *ᵥ x + q) i)) →
      ∃ z : Fin 5→ℝ, (∀ i, 0 ≤ z i) ∧ (∀ i, 0 ≤ (A *ᵥ z + q) i) ∧
        (∀ i, z i * (A *ᵥ z + q) i = 0)) :
    ∀ T : Finset (Fin 5), 0 ≤ minor A T :=
  stone_order_five A ((fully_iff A).2 he) hq

#print axioms stone_order_five_explicit
#print axioms positive_case
#print axioms stone_order_five
end StoneFive.Pivots
