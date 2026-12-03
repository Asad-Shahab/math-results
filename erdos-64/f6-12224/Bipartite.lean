import MixedCharge
import PortProof
namespace F614040
open EG64
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bipartOK (v : Nat) : Bool :=
  (nbr v).all (fun w => bipart w == !bipart v)
theorem bipPart0 : (List.range 36).all (fun j => bipartOK (j+0)) = true := by decide
theorem bipPart36 : (List.range 36).all (fun j => bipartOK (j+36)) = true := by decide
theorem bipPart72 : (List.range 36).all (fun j => bipartOK (j+72)) = true := by decide
theorem bipPart108 : (List.range 36).all (fun j => bipartOK (j+108)) = true := by decide
theorem bipPart144 : (List.range 36).all (fun j => bipartOK (j+144)) = true := by decide
theorem bipPart180 : (List.range 36).all (fun j => bipartOK (j+180)) = true := by decide
theorem bipPart216 : (List.range 36).all (fun j => bipartOK (j+216)) = true := by decide
theorem bipPart252 : (List.range 36).all (fun j => bipartOK (j+252)) = true := by decide
theorem bipPart288 : (List.range 36).all (fun j => bipartOK (j+288)) = true := by decide
theorem bipPart324 : (List.range 36).all (fun j => bipartOK (j+324)) = true := by decide
theorem bipPart360 : (List.range 36).all (fun j => bipartOK (j+360)) = true := by decide
theorem bipPart396 : (List.range 36).all (fun j => bipartOK (j+396)) = true := by decide
theorem bipPart432 : (List.range 36).all (fun j => bipartOK (j+432)) = true := by decide
theorem bipPart468 : (List.range 36).all (fun j => bipartOK (j+468)) = true := by decide
theorem bipPart504 : (List.range 36).all (fun j => bipartOK (j+504)) = true := by decide
theorem bipPart540 : (List.range 36).all (fun j => bipartOK (j+540)) = true := by decide
theorem bipPart576 : (List.range 36).all (fun j => bipartOK (j+576)) = true := by decide
theorem bipPart612 : (List.range 36).all (fun j => bipartOK (j+612)) = true := by decide
theorem bipPart648 : (List.range 36).all (fun j => bipartOK (j+648)) = true := by decide
theorem bipPart684 : (List.range 36).all (fun j => bipartOK (j+684)) = true := by decide
theorem bipPart720 : (List.range 36).all (fun j => bipartOK (j+720)) = true := by decide
theorem bipPart756 : (List.range 36).all (fun j => bipartOK (j+756)) = true := by decide
theorem bipPart792 : (List.range 36).all (fun j => bipartOK (j+792)) = true := by decide
theorem bipPart828 : (List.range 36).all (fun j => bipartOK (j+828)) = true := by decide
theorem bipPart864 : (List.range 36).all (fun j => bipartOK (j+864)) = true := by decide
theorem bipPart900 : (List.range 36).all (fun j => bipartOK (j+900)) = true := by decide
theorem allBipart (u : Nat) (hu : u < 936) : (bipartOK u) = true := by
  apply vertexCheck (step:=36) (count:=26) _ (by decide) u hu
  intro i hi
  by_cases split : i < 13
  · by_cases split : i < 6
    · by_cases split : i < 3
      · by_cases split : i < 1
        · have eq : i = 0 := by omega
          subst i
          exact bipPart0
        · by_cases split : i < 2
          · have eq : i = 1 := by omega
            subst i
            exact bipPart36
          · have eq : i = 2 := by omega
            subst i
            exact bipPart72
      · by_cases split : i < 4
        · have eq : i = 3 := by omega
          subst i
          exact bipPart108
        · by_cases split : i < 5
          · have eq : i = 4 := by omega
            subst i
            exact bipPart144
          · have eq : i = 5 := by omega
            subst i
            exact bipPart180
    · by_cases split : i < 9
      · by_cases split : i < 7
        · have eq : i = 6 := by omega
          subst i
          exact bipPart216
        · by_cases split : i < 8
          · have eq : i = 7 := by omega
            subst i
            exact bipPart252
          · have eq : i = 8 := by omega
            subst i
            exact bipPart288
      · by_cases split : i < 11
        · by_cases split : i < 10
          · have eq : i = 9 := by omega
            subst i
            exact bipPart324
          · have eq : i = 10 := by omega
            subst i
            exact bipPart360
        · by_cases split : i < 12
          · have eq : i = 11 := by omega
            subst i
            exact bipPart396
          · have eq : i = 12 := by omega
            subst i
            exact bipPart432
  · by_cases split : i < 19
    · by_cases split : i < 16
      · by_cases split : i < 14
        · have eq : i = 13 := by omega
          subst i
          exact bipPart468
        · by_cases split : i < 15
          · have eq : i = 14 := by omega
            subst i
            exact bipPart504
          · have eq : i = 15 := by omega
            subst i
            exact bipPart540
      · by_cases split : i < 17
        · have eq : i = 16 := by omega
          subst i
          exact bipPart576
        · by_cases split : i < 18
          · have eq : i = 17 := by omega
            subst i
            exact bipPart612
          · have eq : i = 18 := by omega
            subst i
            exact bipPart648
    · by_cases split : i < 22
      · by_cases split : i < 20
        · have eq : i = 19 := by omega
          subst i
          exact bipPart684
        · by_cases split : i < 21
          · have eq : i = 20 := by omega
            subst i
            exact bipPart720
          · have eq : i = 21 := by omega
            subst i
            exact bipPart756
      · by_cases split : i < 24
        · by_cases split : i < 23
          · have eq : i = 22 := by omega
            subst i
            exact bipPart792
          · have eq : i = 23 := by omega
            subst i
            exact bipPart828
        · by_cases split : i < 25
          · have eq : i = 24 := by omega
            subst i
            exact bipPart864
          · have eq : i = 25 := by omega
            subst i
            exact bipPart900

theorem colorFlip {v w : V} (e : B v w) : bipart w.val = !bipart v.val := by
  exact beq_iff_eq.mp ((List.all_eq_true.mp (allBipart v.val v.isLt)) w.val e)

theorem baseEven {n : Nat} (c : ClosedSeq V B n) : n%2=0 := by
  have h (i : Nat) (hi : i≤n) :
    bipart (c.x i).val = if i%2=0 then bipart (c.x 0).val else !bipart (c.x 0).val := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h0 := ih (by omega)
      have qe := colorFlip (c.adjacent i (by omega))
      rw [qe,h0]
      by_cases e : i%2=0
      · have enz : (i+1)%2≠0 := by omega
        simp [e,enz]
      · have ez : (i+1)%2=0 := by omega
        simp [e,ez]
  have hh := h n (by omega)
  rw [c.close] at hh
  by_cases e : n%2=0
  · exact e
  · have : bipart (c.x 0).val = !(bipart (c.x 0).val) := by simpa [e] using hh
    cases hb : bipart (c.x 0).val <;> simp [hb] at this
#print axioms baseEven
end F614040
