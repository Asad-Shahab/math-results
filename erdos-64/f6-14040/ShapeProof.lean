import ShapeData
import Escape
namespace F614040
theorem block {p : Nat → Bool} {u offset size : Nat}
    (h : (List.range size).all (fun j => p (j+offset)) = true)
    (lo : offset ≤ u) (hi : u < offset+size) : p u = true := by
  have he := (List.all_eq_true.mp h) (u-offset)
    (List.mem_range.mpr (by omega))
  rw [show u-offset+offset=u by omega] at he
  exact he
theorem vertexCheck {p : Nat → Bool} {step count : Nat}
    (h : ∀ i, i<count → (List.range step).all (fun j => p (j+step*i)) = true)
    (st : 0<step) (u : Nat) (hu : u<step*count) : p u = true := by
  have hi : u/step<count := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hu)
  have eq : u % step + step*(u/step)=u := Nat.mod_add_div _ _
  have le := Nat.mod_lt u st
  apply block (h (u/step) hi) <;> omega
theorem allShape (u : Nat) (hu : u < 936) : (degreeGood u && orientGood u) = true := by
  apply vertexCheck (step:=36) (count:=26) _ (by decide) u hu
  intro i hi
  by_cases split : i < 13
  · by_cases split : i < 6
    · by_cases split : i < 3
      · by_cases split : i < 1
        · have eq : i = 0 := by omega
          subst i
          exact shape0
        · by_cases split : i < 2
          · have eq : i = 1 := by omega
            subst i
            exact shape36
          · have eq : i = 2 := by omega
            subst i
            exact shape72
      · by_cases split : i < 4
        · have eq : i = 3 := by omega
          subst i
          exact shape108
        · by_cases split : i < 5
          · have eq : i = 4 := by omega
            subst i
            exact shape144
          · have eq : i = 5 := by omega
            subst i
            exact shape180
    · by_cases split : i < 9
      · by_cases split : i < 7
        · have eq : i = 6 := by omega
          subst i
          exact shape216
        · by_cases split : i < 8
          · have eq : i = 7 := by omega
            subst i
            exact shape252
          · have eq : i = 8 := by omega
            subst i
            exact shape288
      · by_cases split : i < 11
        · by_cases split : i < 10
          · have eq : i = 9 := by omega
            subst i
            exact shape324
          · have eq : i = 10 := by omega
            subst i
            exact shape360
        · by_cases split : i < 12
          · have eq : i = 11 := by omega
            subst i
            exact shape396
          · have eq : i = 12 := by omega
            subst i
            exact shape432
  · by_cases split : i < 19
    · by_cases split : i < 16
      · by_cases split : i < 14
        · have eq : i = 13 := by omega
          subst i
          exact shape468
        · by_cases split : i < 15
          · have eq : i = 14 := by omega
            subst i
            exact shape504
          · have eq : i = 15 := by omega
            subst i
            exact shape540
      · by_cases split : i < 17
        · have eq : i = 16 := by omega
          subst i
          exact shape576
        · by_cases split : i < 18
          · have eq : i = 17 := by omega
            subst i
            exact shape612
          · have eq : i = 18 := by omega
            subst i
            exact shape648
    · by_cases split : i < 22
      · by_cases split : i < 20
        · have eq : i = 19 := by omega
          subst i
          exact shape684
        · by_cases split : i < 21
          · have eq : i = 20 := by omega
            subst i
            exact shape720
          · have eq : i = 21 := by omega
            subst i
            exact shape756
      · by_cases split : i < 24
        · by_cases split : i < 23
          · have eq : i = 22 := by omega
            subst i
            exact shape792
          · have eq : i = 23 := by omega
            subst i
            exact shape828
        · by_cases split : i < 25
          · have eq : i = 24 := by omega
            subst i
            exact shape864
          · have eq : i = 25 := by omega
            subst i
            exact shape900
end F614040
namespace F614040
theorem degreeFacts {u : Nat} (hu : u < 936) :
    (nbr u).length = 3 ∧ chosen u ∈ nbr u ∧
    (∀ v, v ∈ nbr u → v < 936 ∧ v ≠ u ∧ u ∈ nbr v) := by
  have hh := (Bool.and_eq_true_iff.mp (allShape u hu)).1
  unfold degreeGood at hh
  simp only [Bool.and_eq_true_iff, beq_iff_eq, List.contains_iff_mem] at hh
  exact ⟨hh.1.1.2, hh.1.2, fun v hv => by
    have x := (List.all_eq_true.mp hh.2) v hv
    have a := of_decide_eq_true (Bool.and_eq_true_iff.mp x).1
    exact ⟨a.1,a.2,List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp x).2⟩⟩

theorem orientationFacts (u : Nat) : tick u < 312 ∧ rank (chosen u) ≤ rank u ∧
    (rank u = 0 → tick (chosen u) = (tick u+1)%312) ∧
    (rank u ≠ 0 → rank (chosen u) < rank u) := by
  by_cases h : u < 936
  · have hh := (Bool.and_eq_true_iff.mp (allShape u h)).2
    unfold orientGood at hh
    obtain ⟨⟨t,r⟩,b⟩ := Bool.and_eq_true_iff.mp hh |>.imp_left Bool.and_eq_true_iff.mp
    refine ⟨of_decide_eq_true t, of_decide_eq_true r, ?_, ?_⟩
    · intro hz
      simpa [hz] using b
    · intro hz
      simpa [hz] using b
  · have rootRank : rank 191 = 0 := by decide
    have rootTick : tick 191 = 0 := by decide
    rw [show chosen u = 191 by rw [chosen, if_neg h],
        show rank u = 0 by rw [rank, if_neg h],
        show tick u = 311 by rw [tick, if_neg h]]
    exact ⟨by decide, Nat.le_of_eq rootRank, fun _ => rootTick, fun bad => (bad rfl).elim⟩

theorem noChosenOrbit (u n : Nat) (hn : 1 ≤ n) (hs : n < 312) :
    orbit chosen n u ≠ u := by
  intro ret
  have h := noShortOrbit (N:=312) (f:=chosen) (rank:=rank) (tick:=tick) (by decide)
    (fun u => (orientationFacts u).2.1) (fun u => (orientationFacts u).2.2.2)
    (fun u => (orientationFacts u).2.2.1) (fun u => (orientationFacts u).1)
    u (n-1) (by omega)
  exact h (by simpa [show n-1+1=n by omega] using ret)
end F614040
