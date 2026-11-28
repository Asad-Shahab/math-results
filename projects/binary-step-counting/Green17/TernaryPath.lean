module
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Prod

/-! Concrete support tests for the path trick in BKLM VI §3.3. The two
preliminary tricks can both use three edges for the Green #17 distribution. -/

public section
namespace Green17

abbrev Sym3 := Fin 3
abbrev Triple (A : Type*) := A × A × A

/-- The six atoms, with the progression roles kept in order. -/
@[expose] def ternaryAtomSupport (x y z : Sym3) : Prop :=
  (y = x ∧ z = x) ∨ (y = x+1 ∧ z = x+2)

instance (x y z : Sym3) : Decidable (ternaryAtomSupport x y z) :=
  inferInstanceAs (Decidable ((y = x ∧ z = x) ∨ (y = x+1 ∧ z = x+2)))

/-- Label sequence of a length-three bipartite path with fixed endpoints. -/
@[expose] def path3 {L X Y : Type*} (R : L → X → Y → Prop) (l : Triple L) (x : X) (y : Y) : Prop :=
  ∃ y' : Y, ∃ x' : X, R l.1 x y' ∧ R l.2.1 x' y' ∧ R l.2.2 x' y

instance {L X Y : Type*} [Fintype X] [Fintype Y] (R : L → X → Y → Prop)
    [∀ l x y, Decidable (R l x y)] (l : Triple L) (x : X) (y : Y) :
    Decidable (path3 R l x y) :=
  inferInstanceAs (Decidable (∃ y' : Y, ∃ x' : X, R l.1 x y' ∧ R l.2.1 x' y' ∧ R l.2.2 x' y))

/-- Two endpoints share a label on the intermediate bipartite graph. -/
theorem first_path_full_xz :
    ∀ x z : Sym3, ∃ y : Triple Sym3, path3 (fun l x z => ternaryAtomSupport x l z) y x z := by
  decide

/-- Every pair of possible endpoints on the x side is joined in two steps
after the first path trick. This shortens the generic connectivity bound. -/
theorem first_path_x_pair_common_y :
    ∀ x x' : Sym3, ∃ (y : Triple Sym3) (z z' : Sym3),
      path3 (fun l x z => ternaryAtomSupport x l z) y x z ∧
      path3 (fun l x z => ternaryAtomSupport x l z) y x' z' := by
  decide

@[expose] def firstPath (x : Sym3) (y : Triple Sym3) (z : Sym3) : Prop :=
  path3 (fun l x z => ternaryAtomSupport x l z) y x z

@[expose] def secondPath (x : Sym3) (y : Triple Sym3) (z : Triple Sym3) : Prop :=
  path3 (fun l x y => firstPath x y l) z x y

theorem second_path_full_xy (x : Sym3) (y : Triple Sym3)
    (hy : ∃ a z : Sym3, firstPath a y z) : ∃ z : Triple Sym3, secondPath x y z := by
  obtain ⟨a,za,ha⟩ := hy
  obtain ⟨y',zx,zx',h1,h2⟩ := first_path_x_pair_common_y x a
  exact ⟨(zx,zx',za), y', a, h1, h2, ha⟩

/-- Explicit finite local support needed for the symmetry argument. -/
theorem third_path_symmetric_support (a b : Sym3) :
    ∃ y : Triple Sym3, ∃ z : Triple Sym3,
      path3 (fun l y z => secondPath l y z) (a,a,b) y z ∧
      path3 (fun l y z => secondPath l y z) (b,a,a) y z := by
  obtain ⟨ya,hya⟩ := first_path_full_xz a 0
  obtain ⟨yb,hyb⟩ := first_path_full_xz b 0
  obtain ⟨z',hz'⟩ := second_path_full_xy a yb ⟨b,0,hyb⟩
  have hA : secondPath a ya (0,0,0) := ⟨ya,a,hya,hya,hya⟩
  have hB : secondPath b yb (0,0,0) := ⟨yb,b,hyb,hyb,hyb⟩
  exact ⟨yb,(0,0,0), ⟨z',yb,hz',hz',hB⟩, ⟨(0,0,0),ya,hB,hA,hA⟩⟩

end Green17
