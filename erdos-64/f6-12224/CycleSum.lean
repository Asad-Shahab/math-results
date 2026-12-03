import WeightedProjection
import HalfCertificate
namespace F614040
open EG64

theorem leastIndex (f : Nat → Nat) (n : Nat) (hn : 0<n) :
    ∃ k, k<n ∧ ∀ i, i<n → f k ≤ f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases nz : n=0
    · refine ⟨0,by omega,?_⟩
      intro i hi
      have eq : i=0 := by omega
      simp [eq]
    · obtain ⟨k,hk,hm⟩ := ih (by omega)
      by_cases h : f k ≤ f n
      · refine ⟨k,by omega,?_⟩
        intro i hi
        by_cases q : i=n
        · simpa [q] using h
        · exact hm i (by omega)
      · refine ⟨n,by omega,?_⟩
        intro i hi
        by_cases q : i=n
        · simp [q]
        · exact Nat.le_trans (by omega) (hm i (by omega))

theorem shift_next {n k i : Nat} (hk : k<n) (hi : i<n) :
    cutShift n k (cycNext n i) = cycNext n (cutShift n k i) := by
  rw [←cutShift_succ hk hi]
  by_cases hs : i+1<n
  · simp [cycNext,hs]
  · have e : i+1=n := by omega
    simp [cycNext,hs,e,cutShift_self hk,cutShift_zero hk]

theorem shift_prev {n k i : Nat} (hk : k<n) (hi : i<n) :
    cutShift n k (cycPrev n i) = cycPrev n (cutShift n k i) := by
  have h : cycPrev n i<n := cycPrev_lt hi
  have q : cutShift n k (cycPrev n i)<n := cutShift_lt hk (by omega)
  have h2 := shift_next hk h
  rw [cyc_next_prev hi] at h2
  rw [h2,cyc_prev_next q]

theorem shifted_range {n k : Nat} (hk : k<n) :
    ((List.range n).map (cutShift n k)).Perm (List.range n) := by
  have nd : ((List.range n).map (cutShift n k)).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply List.Pairwise.imp_mem.mpr
    have src := (List.Pairwise.imp_mem (R:=fun x y : Nat => x≠y) (l:=List.range n)).mp List.nodup_range
    refine src.imp ?_
    intro i j ne him hjm hEq
    exact ne him hjm (cutShift_inj hk (List.mem_range.mp him) (List.mem_range.mp hjm) hEq)
  apply (List.perm_ext_iff_of_nodup nd List.nodup_range).mpr
  intro a
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    exact List.mem_range.mpr (cutShift_lt hk (by have := List.mem_range.mp hi; omega))
  · intro h
    have ha := List.mem_range.mp h
    let j := if k≤a then a-k else n+a-k
    have hj : j<n := by unfold j; split <;> omega
    have eq : cutShift n k j=a := by unfold cutShift j; split <;> split <;> omega
    exact List.mem_map.mpr ⟨j,List.mem_range.mpr hj,eq⟩

theorem rotateCharge {X : Type} {Q : X→X→Prop} {n k : Nat} (c : ClosedSeq X Q n)
    (ch : X→X→X→Nat) (hk : k<n) :
    cycleCharge ch (c.rotate k hk) = cycleCharge ch c := by
  let cost : Nat→Nat := fun i => ch (c.x (cycPrev n i)) (c.x i) (c.x (cycNext n i))
  have hmap : (List.range n).map (fun i => ch ((c.rotate k hk).x (cycPrev n i))
      ((c.rotate k hk).x i) ((c.rotate k hk).x (cycNext n i))) =
      (List.range n).map (fun i => cost (cutShift n k i)) := by
    apply List.map_congr_left
    intro i hi
    have ha := List.mem_range.mp hi
    simp only [ClosedSeq.rotate,cost, shift_prev hk ha,shift_next hk ha]
  unfold cycleCharge
  rw [hmap]
  change ((List.range n).map (cost ∘ cutShift n k)).sum = ((List.range n).map cost).sum
  rw [←List.map_map]
  have p := (shifted_range hk).map cost
  simp only [List.sum_eq_foldr]
  apply p.foldr_eq'
  intro x _ y _ z
  omega

theorem sequenceChargeLower {X : Type} {Q : X→X→Prop} {n : Nat}
    (c : ClosedSeq X Q n) (ch : X→X→X→Nat)
    (lb : ∀ a b d, 3 ≤ ch a b d) : 3*n ≤ cycleCharge ch c := by
  unfold cycleCharge
  induction n with
  | zero => simp
  | succ k =>
    let t := fun i => ch (c.x (cycPrev (k+1) i)) (c.x i) (c.x (cycNext (k+1) i))
    have h (m : Nat) : 3*m ≤ ((List.range m).map t).sum := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ,List.map_append,List.sum_append]
        simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
        have hm : 3≤t m := lb _ _ _
        omega
    exact h (k+1)
end F614040
