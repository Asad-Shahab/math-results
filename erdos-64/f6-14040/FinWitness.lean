import ConcreteNoCycles
namespace F614040
open EG64

def decode14040 (i : Fin 14040) : A :=
  (⟨i.val / 15, by have := i.isLt; omega⟩, ⟨i.val % 15, Nat.mod_lt _ (by decide)⟩)

def encode14040 (a : A) : Fin 14040 :=
  ⟨15*a.1.val+a.2.val, by have := a.1.isLt; have := a.2.isLt; omega⟩

theorem encode_decode14040 (i : Fin 14040) : encode14040 (decode14040 i) = i := by
  apply Fin.eq_of_val_eq
  change 15*(i.val / 15) + i.val % 15 = i.val
  exact (Nat.add_comm _ _).trans (Nat.mod_add_div _ _)

theorem decode_encode14040 (a : A) : decode14040 (encode14040 a) = a := by
  have h := a.2.isLt
  apply Prod.ext <;> apply Fin.eq_of_val_eq
  · change (15*a.1.val+a.2.val)/15 = a.1.val
    omega
  · change (15*a.1.val+a.2.val)%15 = a.2.val
    omega

def adjacency14040 (i j : Fin 14040) : Prop := R (decode14040 i) (decode14040 j)

theorem adjacency14040_symm {i j} (h : adjacency14040 i j) : adjacency14040 j i :=
  rSym h

theorem adjacency14040_irrefl (i : Fin 14040) : ¬ adjacency14040 i i := rIrrefl _

theorem adjacency14040_cycles (hgirth : ∀ {m}, ClosedSeq V B m → 16 ≤ m)
    {n} (hn : BadLength n) :
    ¬ Nonempty (ClosedSeq (Fin 14040) adjacency14040 n) := by
  rintro ⟨c⟩
  apply noBadCycle_of_girth (fun {_} => hgirth) hn
  refine ⟨⟨fun i => decode14040 (c.x i), c.lengthAtLeastThree, congrArg decode14040 c.close,
    ?_, c.adjacent⟩⟩
  intro i j hi hj he
  apply c.injective i j hi hj
  have h := congrArg encode14040 he
  simpa only [encode_decode14040] using h

theorem adjacency14040_cubic_of
    (deg : ∀ a : A, ∃ x y z : A, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      ∀ b, R a b ↔ b = x ∨ b = y ∨ b = z)
    (a : Fin 14040) : ∃ x y z : Fin 14040, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      ∀ b, adjacency14040 a b ↔ b = x ∨ b = y ∨ b = z := by
  obtain ⟨x,y,z,nxy,nxz,nyz,all⟩ := deg (decode14040 a)
  have ene {u v : A} (h : u ≠ v) : encode14040 u ≠ encode14040 v := by
    intro eq
    apply h
    simpa only [decode_encode14040] using congrArg decode14040 eq
  refine ⟨encode14040 x,encode14040 y,encode14040 z,ene nxy,ene nxz,ene nyz,?_⟩
  intro b
  have eq {u : A} : decode14040 b = u ↔ b = encode14040 u := by
    constructor
    · intro h
      simpa only [encode_decode14040] using congrArg encode14040 h
    · intro h
      simpa only [decode_encode14040] using congrArg decode14040 h
  change R (decode14040 a) (decode14040 b) ↔ _
  rw [all,eq,eq,eq]

#print axioms adjacency14040_cycles
#print axioms adjacency14040_cubic_of
end F614040
