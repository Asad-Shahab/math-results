import MixedLocal
import MixedCharge
import PortProof

namespace F614040.Mixed
open EG19980 EG64

abbrev A := {a : F614040.A // permitted (short a.1.val) a.2.val = true}
abbrev f (a : A) : V := a.val.1
abbrev slot (a : A) : Fin 15 := a.val.2

theorem vertExt {a b : A} (h : f a = f b) (k : slot a = slot b) : a = b :=
  Subtype.ext (Prod.ext h k)

def R (a b : A) : Prop :=
  (f a = f b ∧ (slot b).val ∈ inside (short (f a).val) (slot a).val) ∨
  (B (f a) (f b) ∧ (slot a).val = portAt (f a).val (f b).val ∧
    (slot b).val = portAt (f b).val (f a).val)

def D (a b : A) : Nat :=
  if (slot a).val ∈ ports then dist (short (f a).val) (portIndex (slot a).val) (slot b).val else 0

theorem insideEdge {a b : A} (h : R a b) (hs : (f a) = (f b)) :
    (slot b).val ∈ inside (short (f a).val) (slot a).val := by
  rcases h with ⟨_,h⟩ | ⟨h,_,_⟩
  · exact h
  · rw [←hs] at h
    exact (bIrrefl _ h).elim

theorem outsideEdge {a b : A} (h : R a b) (hs : (f a) ≠ (f b)) :
    B (f a) (f b) ∧ (slot a).val = portAt (f a).val (f b).val ∧ (slot b).val = portAt (f b).val (f a).val := by
  rcases h with ⟨h,_⟩ | h
  · exact (hs h).elim
  · exact h

theorem rSym {a b : A} (h : R a b) : R b a := by
  rcases h with ⟨e,h⟩ | ⟨e,h1,h2⟩
  · refine Or.inl ⟨e.symm, ?_⟩
    rw [← e]
    exact ((localShape _ (slot a).isLt a.property).2 _ h).2.2
  · exact Or.inr ⟨bSym e,h2,h1⟩

theorem rIrrefl (a : A) : ¬ R a a :=
  fun h => ((localShape _ (slot a).isLt a.property).2 _ (insideEdge h rfl)).1.2 rfl

theorem uniqueOutside {a b c d : A} (hab : R a b) (hcd : R c d)
    (hne : (f a) ≠ (f b)) (e : EG64.SameEdge (f a) (f b) (f c) (f d)) :
    EG64.SameEdge a b c d := by
  have h1 := outsideEdge hab hne
  rcases e with ⟨e1,e2⟩ | ⟨e1,e2⟩
  · have ne : (f c) ≠ (f d) := by simpa [←e1,←e2] using hne
    have h2 := outsideEdge hcd ne
    rw [←e1,←e2] at h2
    exact Or.inl ⟨vertExt e1 (Fin.ext (h1.2.1.trans h2.2.1.symm)),
                 vertExt e2 (Fin.ext (h1.2.2.trans h2.2.2.symm))⟩
  · have ne : (f c) ≠ (f d) := by simpa [←e1,←e2] using Ne.symm hne
    have h2 := outsideEdge hcd ne
    rw [←e1,←e2] at h2
    exact Or.inr ⟨vertExt e1 (Fin.ext (h1.2.1.trans h2.2.2.symm)),
                 vertExt e2 (Fin.ext (h1.2.2.trans h2.2.1.symm))⟩

theorem gadgetZero (a : A) : D a a = 0 := by
  by_cases h : (slot a).val ∈ ports
  · simpa [D,h] using localPortZero (short (f a).val) (slot a).val h
  · simp [D,h]

theorem gadgetStep {a b d : A} (eq : f a = f b) (eq' : f b = f d) (h : R b d) :
    D a d ≤ D a b + 1 := by
  by_cases hport : (slot a).val ∈ ports
  · simp only [D, if_pos hport]
    rw [eq]
    exact localDistance _ _ _ _ (localPortIndex _ hport) (slot b).isLt b.property (insideEdge h eq')
  · simp [D,hport]

theorem portAt_eq_14 (u v : Nat) : portAt u v = 14 ↔ chosen u = v := by
  unfold portAt
  by_cases h : v = chosen u
  · simp [h]
  · rw [if_neg h]
    split <;> simp [Ne.symm h]

theorem gadgetPorts {a b d e : A} (ab : R a b) (de : R d e)
    (hne1 : f a ≠ f b) (hne2 : f d ≠ f e) (same : f b = f d) (ne : f a ≠ f e) :
    chargeMix (f a) (f b) (f e) ≤ D b d + 1 := by
  have A1 := outsideEdge ab hne1
  have A2 := outsideEdge de hne2
  have Pb := portNeighbor (bSym A1.1)
  have Pd := portNeighbor A2.1
  have hb := A1.2.2
  have hd := A2.2.1
  have dif : (slot b).val ≠ (slot d).val := by
    intro eq
    apply ne
    apply Fin.ext
    have ob : PortNbr (f b).val (slot b).val = (f a).val := by rw [hb]; exact Pb.2
    have od : PortNbr (f d).val (slot d).val = (f e).val := by rw [hd]; exact Pd.2
    rw [← same, ← eq] at od
    exact ob.symm.trans od
  have p1 : (slot b).val ∈ ports := by rw [hb]; exact Pb.1
  have p2 : (slot d).val ∈ ports := by rw [hd]; exact Pd.1
  have bb : (slot b).val = 14 ↔ chosen (f b).val = (f a).val := by
    rw [hb,portAt_eq_14]
  have dd : (slot d).val = 14 ↔ chosen (f b).val = (f e).val := by
    rw [hd,← same,portAt_eq_14]
  simpa [D,p1,chargeMix,chargeRaw,bb,dd] using
    localPortCharge (short (f b).val) (slot b).val (slot d).val p1 p2 dif

end F614040.Mixed
