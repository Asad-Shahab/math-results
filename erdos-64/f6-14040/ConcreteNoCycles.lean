import CycleCrossLength
import PortProof
import Escape
namespace F614040
open EG64

theorem finNext_eq_next {n i : Nat} (hi : i < n) :
    EG64.cycNext n i = F614040.next n i := by
  unfold EG64.cycNext F614040.next
  split
  · rename_i h
    rw [Nat.mod_eq_of_lt h]
  · have eq : i+1=n := by omega
    rw [eq,Nat.mod_self]

theorem concreteEscape {m : Nat} (v : Fin m → V) (hm : m = 16) :
    ∃ i, U (v i) ≠ v (prevFin i) ∧ U (v i) ≠ v (nextFin i) := by
  classical
  by_cases exists_escape : ∃ i, U (v i) ≠ v (prevFin i) ∧ U (v i) ≠ v (nextFin i)
  · exact exists_escape
  exfalso
  let x := fun j => (v ⟨j % m,Nat.mod_lt _ (by omega)⟩).val
  apply noCycleAllChosen (f := chosen) (n := m) (by omega) x
    (fun u => noChosenOrbit u 2 (by omega) (by omega))
    (fun u => noChosenOrbit u m (by omega) (by omega))
  intro j hj
  let z : Fin m := ⟨j,hj⟩
  have step : U (v z) = v (nextFin z) ∨ U (v z) = v (prevFin z) := by
    by_cases H : U (v z) = v (nextFin z)
    · exact Or.inl H
    · exact Or.inr (Classical.byContradiction (fun K => exists_escape ⟨z,K,H⟩))
  have hx : x j = (v z).val := by
    simp [x,z,Nat.mod_eq_of_lt hj]
  have xn : x (F614040.next m j) = (v (nextFin z)).val := by
    have H := cycNext_lt (n := m) (i := j) (by omega)
    rw [finNext_eq_next hj] at H
    simp only [x,Nat.mod_eq_of_lt H]
    congr 2
    apply Fin.eq_of_val_eq
    exact (finNext_eq_next hj).symm
  have xp : x (F614040.prev m j) = (v (prevFin z)).val := by
    have H := cycPrev_lt hj
    change F614040.prev m j < m at H
    simp only [x,Nat.mod_eq_of_lt H]
    rfl
  rw [hx,xn,xp]
  exact step.imp (fun h => congrArg Fin.val h) (fun h => congrArg Fin.val h)

def BadLength (n : Nat) : Prop :=
  n = 4 ∨ n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64

theorem contained_noBadLength {n : Nat} (c : ClosedSeq A R n)
    (hn : BadLength n)
    (hs : ∀ i, i < n → (c.x i).1 = (c.x (i+1)).1) : False := by
  have hc := c.constant_base_of_no_cross Prod.fst hs
  let w : Nat → Nat := fun i => (c.x i).2.val
  have winj (i j : Nat) (hi : i < n) (hj : j < n) (he : w i = w j) : i = j :=
    c.injective i j hi hj (Prod.ext ((hc i (by omega)).trans (hc j (by omega)).symm)
      (Fin.eq_of_val_eq he))
  have length : n ≤ 15 := by
    let l := List.ofFn (fun i : Fin n => w i.val)
    have len : l.length = n := by simp [l]
    have nd : l.Nodup := by
      rw [List.nodup_iff_pairwise_ne,List.pairwise_iff_getElem]
      intro i j hi hj hij heq
      have hi' : i < n := by omega
      have hj' : j < n := by omega
      change (List.ofFn (fun i : Fin n => w i.val))[i] =
        (List.ofFn (fun i : Fin n => w i.val))[j] at heq
      simp only [List.getElem_ofFn] at heq
      have eq := winj i j hi' hj' heq
      omega
    have ss : l ⊆ List.range 15 := by
      intro i h
      change i ∈ List.ofFn (fun j : Fin n => w j.val) at h
      obtain ⟨z,hz⟩ := List.mem_ofFn.mp h
      rw [← hz]
      exact List.mem_range.mpr (c.x z.val).2.isLt
    have cap := nd.length_le_of_subset ss
    rw [len,List.length_range] at cap
    exact cap
  apply noBadGadgetCycle w n
  · unfold BadLength at hn
    omega
  · exact (c.x 0).2.isLt
  · exact fun i hi => insideEdge (c.adjacent _ hi) (hs _ hi)
  · exact winj
  · exact congrArg (fun a : A => a.2.val) c.close

/-- Checked integration: the lifted 14,040-vertex graph has none of
the five prohibited cycle lengths under the certified base girth. -/
theorem noBadCycle_of_girth (hgirth : ∀ {m}, ClosedSeq V B m → 16 ≤ m)
    {n : Nat} (hn : BadLength n) : ¬ Nonempty (ClosedSeq A R n) := by
  rintro ⟨c⟩
  classical
  by_cases hex : ∃ i, i < n ∧ (c.x i).1 ≠ (c.x (i+1)).1
  · have big := crossCycle_longer_than_four_girth (B := B) (g := 16) c Prod.fst D U hex
      atMostThree (fun {_ _} => bSym) bIrrefl
      (fun {_ _} h hne => (outsideEdge h hne).1)
      (fun {_ _ _ _} => uniqueOutside) (fun {_} => hgirth)
      (fun {_} v h _ _ => concreteEscape v h) gadgetZero
      (fun {_ _ _} => gadgetStep) (fun {_ _ _ _} => gadgetPorts)
    unfold BadLength at hn
    omega
  · apply contained_noBadLength c hn
    intro i hi
    exact Classical.byContradiction (fun H => hex ⟨i,hi,H⟩)

#print axioms noBadCycle_of_girth
end F614040
