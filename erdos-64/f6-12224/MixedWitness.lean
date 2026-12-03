import WeightedProjection

namespace EG64

def PowersThrough64 {A : Type} (R : A → A → Prop) : Prop :=
  ∀ k, 2 ≤ k → k ≤ 6 → ¬ Nonempty (ClosedSeq A R (2^k))

structure WeightedLift (A V : Type) (R : A → A → Prop) (B : V → V → Prop) where
  fiber : A → V
  dist : A → A → Nat
  charge : V → V → V → Nat
  degree : AtMostThree B
  symm : ∀ {a b}, B a b → B b a
  irr : ∀ a, ¬ B a a
  base : ∀ {a b}, R a b → fiber a ≠ fiber b → B (fiber a) (fiber b)
  unique : ∀ {a b z w}, R a b → R z w → fiber a ≠ fiber b →
    SameEdge (fiber a) (fiber b) (fiber z) (fiber w) → SameEdge a b z w
  zeroDist : ∀ a, dist a a = 0
  stepDist : ∀ {a b d}, fiber a = fiber b → fiber b = fiber d → R b d →
    dist a d ≤ dist a b + 1
  ports : ∀ {a b d e}, R a b → R d e → fiber a ≠ fiber b → fiber d ≠ fiber e →
    fiber b = fiber d → fiber a ≠ fiber e →
    charge (fiber a) (fiber b) (fiber e) ≤ dist b d + 1

theorem WeightedLift.noPowersThrough64 {A V : Type} {R : A → A → Prop}
    {B : V → V → Prop} (w : WeightedLift A V R B)
    (hweight : ∀ {m} (b : ClosedSeq V B m), 65 ≤ cycleCharge w.charge b)
    (hinside : ∀ k, 2 ≤ k → k ≤ 6 → ∀ c : ClosedSeq A R (2^k),
      (∀ i, i < 2^k → w.fiber (c.x i) = w.fiber (c.x (i+1))) → False) :
    PowersThrough64 R := by
  intro k lo hi
  rintro ⟨c⟩
  classical
  by_cases hex : ∃ i, i < 2^k ∧ w.fiber (c.x i) ≠ w.fiber (c.x (i+1))
  · have big := crossCycle_charge_lower_bound c w.fiber w.dist w.charge hex w.degree
      (fun {_ _} => w.symm) w.irr (fun {_ _} => w.base)
      (fun {_ _ _ _} => w.unique) (fun {_} => hweight) w.zeroDist
      (fun {_ _ _} => w.stepDist) (fun {_ _ _ _} => w.ports)
    have h : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl <;> omega
  · exact hinside k lo hi c (fun i hi =>
      Classical.byContradiction fun h => hex ⟨i, hi, h⟩)

structure FinTransport (A : Type) (N : Nat) where
  encode : A → Fin N
  decode : Fin N → A
  encDec : ∀ i, encode (decode i) = i
  decEnc : ∀ a, decode (encode a) = a

def CubicOn {A : Type} (R : A → A → Prop) : Prop :=
  ∀ a, ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ∀ b, R a b ↔ b = x ∨ b = y ∨ b = z

def FinTransport.pullback {A : Type} {N : Nat} (t : FinTransport A N)
    (R : A → A → Prop) (i j : Fin N) : Prop := R (t.decode i) (t.decode j)

theorem FinTransport.pullback_cubic {A : Type} {N : Nat}
    (t : FinTransport A N) {R : A → A → Prop} (h : CubicOn R) :
    CubicOn (t.pullback R) := by
  intro a
  obtain ⟨x,y,z,nxy,nxz,nyz,all⟩ := h (t.decode a)
  have ene {u v : A} (h : u ≠ v) : t.encode u ≠ t.encode v := by
    intro eq
    apply h
    simpa only [t.decEnc] using congrArg t.decode eq
  refine ⟨t.encode x,t.encode y,t.encode z,ene nxy,ene nxz,ene nyz,?_⟩
  intro b
  have eq {u : A} : t.decode b = u ↔ b = t.encode u := by
    constructor
    · intro h
      simpa only [t.encDec] using congrArg t.encode h
    · intro h
      simpa only [t.decEnc] using congrArg t.decode h
  change R (t.decode a) (t.decode b) ↔ _
  rw [all,eq,eq,eq]

theorem FinTransport.pullback_noPowers {A : Type} {N : Nat}
    (t : FinTransport A N) {R : A → A → Prop} (h : PowersThrough64 R) :
    PowersThrough64 (t.pullback R) := by
  intro k lo hi
  rintro ⟨c⟩
  apply h k lo hi
  refine ⟨⟨fun i => t.decode (c.x i), c.lengthAtLeastThree, congrArg t.decode c.close,
    ?_, c.adjacent⟩⟩
  intro i j hi hj he
  apply c.injective i j hi hj
  simpa only [t.encDec] using congrArg t.encode he

#print axioms WeightedLift.noPowersThrough64
#print axioms FinTransport.pullback_noPowers
end EG64

namespace EG64

theorem WeightedLift.finWitness {A V : Type} {N : Nat} {R : A → A → Prop}
    {B : V → V → Prop} (w : WeightedLift A V R B)
    (hweight : ∀ {m} (b : ClosedSeq V B m), 65 ≤ cycleCharge w.charge b)
    (hinside : ∀ k, 2 ≤ k → k ≤ 6 → ∀ c : ClosedSeq A R (2^k),
      (∀ i, i < 2^k → w.fiber (c.x i) = w.fiber (c.x (i+1))) → False)
    (hSym : ∀ {a b}, R a b → R b a)
    (hIrr : ∀ a, ¬ R a a) (hCubic : CubicOn R) (t : FinTransport A N) :
    ∃ r : Fin N → Fin N → Prop,
      (∀ a b, r a b → r b a) ∧ (∀ a, ¬ r a a) ∧ CubicOn r ∧ PowersThrough64 r := by
  exact ⟨t.pullback R, fun _ _ => hSym, fun i => hIrr (t.decode i),
    t.pullback_cubic hCubic, t.pullback_noPowers (w.noPowersThrough64 hweight hinside)⟩

#print axioms WeightedLift.finWitness
end EG64
