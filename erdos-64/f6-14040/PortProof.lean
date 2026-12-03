import PortChecks
import ShapeProof
import GadgetProof
import CycleBudget
import CycleRotate
namespace F614040
theorem allPort (u : Nat) (hu : u < 936) : (portGood u) = true := by
  apply vertexCheck (step:=36) (count:=26) _ (by decide) u hu
  intro i hi
  by_cases split : i < 13
  · by_cases split : i < 6
    · by_cases split : i < 3
      · by_cases split : i < 1
        · have eq : i = 0 := by omega
          subst i
          exact ppart0
        · by_cases split : i < 2
          · have eq : i = 1 := by omega
            subst i
            exact ppart36
          · have eq : i = 2 := by omega
            subst i
            exact ppart72
      · by_cases split : i < 4
        · have eq : i = 3 := by omega
          subst i
          exact ppart108
        · by_cases split : i < 5
          · have eq : i = 4 := by omega
            subst i
            exact ppart144
          · have eq : i = 5 := by omega
            subst i
            exact ppart180
    · by_cases split : i < 9
      · by_cases split : i < 7
        · have eq : i = 6 := by omega
          subst i
          exact ppart216
        · by_cases split : i < 8
          · have eq : i = 7 := by omega
            subst i
            exact ppart252
          · have eq : i = 8 := by omega
            subst i
            exact ppart288
      · by_cases split : i < 11
        · by_cases split : i < 10
          · have eq : i = 9 := by omega
            subst i
            exact ppart324
          · have eq : i = 10 := by omega
            subst i
            exact ppart360
        · by_cases split : i < 12
          · have eq : i = 11 := by omega
            subst i
            exact ppart396
          · have eq : i = 12 := by omega
            subst i
            exact ppart432
  · by_cases split : i < 19
    · by_cases split : i < 16
      · by_cases split : i < 14
        · have eq : i = 13 := by omega
          subst i
          exact ppart468
        · by_cases split : i < 15
          · have eq : i = 14 := by omega
            subst i
            exact ppart504
          · have eq : i = 15 := by omega
            subst i
            exact ppart540
      · by_cases split : i < 17
        · have eq : i = 16 := by omega
          subst i
          exact ppart576
        · by_cases split : i < 18
          · have eq : i = 17 := by omega
            subst i
            exact ppart612
          · have eq : i = 18 := by omega
            subst i
            exact ppart648
    · by_cases split : i < 22
      · by_cases split : i < 20
        · have eq : i = 19 := by omega
          subst i
          exact ppart684
        · by_cases split : i < 21
          · have eq : i = 20 := by omega
            subst i
            exact ppart720
          · have eq : i = 21 := by omega
            subst i
            exact ppart756
      · by_cases split : i < 24
        · by_cases split : i < 23
          · have eq : i = 22 := by omega
            subst i
            exact ppart792
          · have eq : i = 23 := by omega
            subst i
            exact ppart828
        · by_cases split : i < 25
          · have eq : i = 24 := by omega
            subst i
            exact ppart864
          · have eq : i = 25 := by omega
            subst i
            exact ppart900
end F614040
namespace F614040
abbrev V := Fin 936
abbrev W := Fin 15
abbrev A := V × W
def B (u v : V) : Prop := v.val ∈ nbr u.val
def R (a b : A) : Prop :=
  (a.1 = b.1 ∧ b.2.val ∈ EG19980.Hn a.2.val) ∨
  (B a.1 b.1 ∧ a.2.val = portAt a.1.val b.1.val ∧ b.2.val = portAt b.1.val a.1.val)
def U (u : V) : V :=
  ⟨chosen u.val, ((degreeFacts u.isLt).2.2 _ (degreeFacts u.isLt).2.1).1⟩
def D (a b : A) : Nat :=
  if a.2.val ∈ EG19980.ports then EG19980.getD (portIndex a.2.val) b.2.val else 0

theorem bSym {u v : V} (h : B u v) : B v u :=
  ((degreeFacts u.isLt).2.2 _ h).2.2

theorem bIrrefl (u : V) : ¬ B u u :=
  fun h => (((degreeFacts u.isLt).2.2 _ h).2.1) rfl

theorem insideEdge {a b : A} (h : R a b) (hs : a.1 = b.1) :
    b.2.val ∈ EG19980.Hn a.2.val := by
  rcases h with ⟨_,h⟩ | ⟨h,_,_⟩
  · exact h
  · rw [←hs] at h
    exact (bIrrefl _ h).elim

theorem outsideEdge {a b : A} (h : R a b) (hs : a.1 ≠ b.1) :
    B a.1 b.1 ∧ a.2.val = portAt a.1.val b.1.val ∧ b.2.val = portAt b.1.val a.1.val := by
  rcases h with ⟨h,_⟩ | h
  · exact (hs h).elim
  · exact h

theorem rSym {a b : A} (h : R a b) : R b a := by
  rcases h with ⟨e,h⟩ | ⟨e,h1,h2⟩
  · exact Or.inl ⟨e.symm, ((hGadget _ a.2.isLt).2 _ h).2.2⟩
  · exact Or.inr ⟨bSym e,h2,h1⟩

theorem rIrrefl (a : A) : ¬ R a a :=
  fun h => ((hGadget _ a.2.isLt).2 _ (insideEdge h rfl)).2.1 rfl

theorem uniqueOutside {a b c d : A} (hab : R a b) (hcd : R c d)
    (hne : a.1 ≠ b.1) (e : EG64.SameEdge a.1 b.1 c.1 d.1) :
    EG64.SameEdge a b c d := by
  have h1 := outsideEdge hab hne
  rcases e with ⟨e1,e2⟩ | ⟨e1,e2⟩
  · have ne : c.1 ≠ d.1 := by simpa [←e1,←e2] using hne
    have h2 := outsideEdge hcd ne
    rw [←e1,←e2] at h2
    exact Or.inl ⟨Prod.ext e1 (Fin.ext (h1.2.1.trans h2.2.1.symm)),
                 Prod.ext e2 (Fin.ext (h1.2.2.trans h2.2.2.symm))⟩
  · have ne : c.1 ≠ d.1 := by simpa [←e1,←e2] using Ne.symm hne
    have h2 := outsideEdge hcd ne
    rw [←e1,←e2] at h2
    exact Or.inr ⟨Prod.ext e1 (Fin.ext (h1.2.1.trans h2.2.2.symm)),
                 Prod.ext e2 (Fin.ext (h1.2.2.trans h2.2.1.symm))⟩

theorem portNeighbor {a b : V} (h : B a b) :
    portAt a.val b.val ∈ EG19980.ports ∧ PortNbr a.val (portAt a.val b.val) = b.val := by
  have q := Bool.and_eq_true_iff.mp (allPort _ a.isLt)
  have z := Bool.and_eq_true_iff.mp ((List.all_eq_true.mp q.2) _ h)
  exact ⟨List.contains_iff_mem.mp z.1, beq_iff_eq.mp z.2⟩

theorem gadgetZero (a : A) : D a a = 0 := by
  by_cases h : a.2.val ∈ EG19980.ports
  · rw [D, if_pos h]
    simp [EG19980.ports] at h
    rcases h with q|q|q <;> rw [q] <;> decide
  · rw [D, if_neg h]

theorem gadgetStep {a b d : A} (_ : a.1 = b.1) (eq : b.1 = d.1) (h : R b d) :
    D a d ≤ D a b + 1 := by
  by_cases t : a.2.val ∈ EG19980.ports
  · simp only [D, if_pos t]
    apply gadgetLipschitz _ _ _ _ b.2.isLt (insideEdge h eq)
    unfold portIndex
    split <;> try decide
    split <;> decide
  · simp [D,t]

theorem gadgetPorts {a b d e : A} (ab : R a b) (de : R d e)
    (hne1 : a.1 ≠ b.1) (hne2 : d.1 ≠ e.1) (same : b.1 = d.1) (ne : a.1 ≠ e.1) :
    3 + 2*EG64.escapeIndicator U a.1 b.1 e.1 ≤ D b d := by
  have A1 := outsideEdge ab hne1
  have A2 := outsideEdge de hne2
  have Pb := portNeighbor (bSym A1.1)
  have Pd := portNeighbor A2.1
  have hb := A1.2.2
  have hd := A2.2.1
  have dif : b.2.val ≠ d.2.val := by
    intro eq
    apply ne
    apply Fin.ext
    have ob : PortNbr b.1.val b.2.val = a.1.val := by rw [hb]; exact Pb.2
    have od : PortNbr d.1.val d.2.val = e.1.val := by rw [hd]; exact Pd.2
    rw [←same,←eq] at od
    exact ob.symm.trans od
  have p1 : b.2.val ∈ EG19980.ports := by rw [hb]; exact Pb.1
  have p2 : d.2.val ∈ EG19980.ports := by rw [hd]; exact Pd.1
  have lb := (portDistances _ _ p1 p2 dif).2.2
  rw [D, if_pos p1]
  rw [EG64.escapeIndicator]
  split
  · rename_i esc
    have bb : b.2.val ≠ 14 := by
      rw [hb]
      have hn : a.1.val ≠ chosen b.1.val := fun he => esc.1 (Fin.ext he.symm)
      simp [portAt, hn]
      split <;> decide
    have dd : d.2.val ≠ 14 := by
      rw [hd,←same]
      have hn : e.1.val ≠ chosen b.1.val := fun he => esc.2 (Fin.ext he.symm)
      simp [portAt, hn]
      split <;> decide
    simpa [bb,dd] using lb
  · split at lb <;> omega
end F614040
namespace F614040
theorem atMostThree : EG64.AtMostThree B := by
  intro v a b c d ha hb hc hd
  have hl := (degreeFacts v.isLt).1
  change a.val ∈ nbr v.val at ha
  change b.val ∈ nbr v.val at hb
  change c.val ∈ nbr v.val at hc
  change d.val ∈ nbr v.val at hd
  obtain ⟨x,y,z,h⟩ : ∃ x y z, nbr v.val = [x,y,z] := by
    generalize hq : nbr v.val = l at hl ⊢
    rcases l with _ | ⟨x,_|⟨y,_|⟨z,_|⟨w,ws⟩⟩⟩⟩ <;> simp at hl ⊢
  simp [h] at ha hb hc hd
  simp only [Fin.ext_iff]
  omega
end F614040
