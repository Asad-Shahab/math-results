import CycleBudget
import CycleRotate
namespace EG64

theorem Projection.weightedBudget {A V : Type} {n : Nat} {R : A → A → Prop}
    {B : V → V → Prop} (c : ClosedSeq A R n) (f : A → V)
    (p : Projection (n := n) c.x f R B) (D : A → A → Nat) (charge : V → V → V → Nat)
    (hzero : ∀ a, D a a = 0)
    (hstep : ∀ {a b d}, f a = f b → f b = f d → R b d → D a d ≤ D a b + 1)
    (hports : ∀ {a b d e : A}, R a b → R d e → f a ≠ f b → f d ≠ f e →
      f b = f d → f a ≠ f e →
      charge (f a) (f b) (f e) ≤ D b d + 1) :
    let m := p.seg.m
    let v := fun j => f (c.x (p.seg.pos j))
    ((List.range m).map (fun j =>
      charge (v (cycPrev m j)) (v j) (v (cycNext m j)))).sum ≤ n := by
  dsimp only
  let v := fun j => f (c.x (p.seg.pos j))
  apply p.seg.sumBudget
  intro j hj
  let i : Fin p.seg.m := ⟨j,hj⟩
  let b := c.x (p.seg.pos i.val)
  let d := c.x (p.seg.liftTail i)
  let a := c.x (p.seg.liftTail (prevFin i))
  let z := c.x (p.seg.liftTail i+1)
  have ha : R a b := by
    have he := c.adjacent _ (p.seg.liftTail_lt (prevFin i))
    rw [p.prev_start c f i] at he
    exact he
  have hb : R d z := c.adjacent _ (p.seg.liftTail_lt i)
  have hab : f a ≠ f b := by
    have ne := p.crosses (prevFin i)
    rw [p.prev_start c f i] at ne
    exact ne
  have hdz : f d ≠ f z := p.crosses i
  have hbd : f b = f d := p.endLabel i
  have haz : f a ≠ f z := by
    intro he
    have hl := p.endLabel (prevFin i)
    have hr := p.nextLabel i
    apply cyc_not_two p.m_ge_three (cycPrev_lt hj)
    have eq : prevFin i = nextFin i := p.injective _ _ (hl.trans (he.trans hr.symm))
    have hv : cycPrev p.seg.m j = cycNext p.seg.m j := congrArg Fin.val eq
    rw [cyc_next_prev hj, hv]
  have hcost := hports ha hb hab hdz hbd haz
  have hl := p.endLabel (prevFin i)
  have hr := p.nextLabel i
  have ub := p.runDistance c f D hzero (fun {_ _ _} => hstep) i
  have ht := p.seg.liftTail_succ i
  change v (cycPrev p.seg.m j) = f a at hl
  change v (cycNext p.seg.m j) = f z at hr
  change charge
    (v (cycPrev p.seg.m j)) (f b) (v (cycNext p.seg.m j)) ≤ _
  rw [hl,hr]
  have hpos := p.seg.inc j hj
  change D b d ≤ p.seg.liftTail i - p.seg.pos j at ub
  change p.seg.liftTail i+1 = p.seg.pos (j+1) at ht
  omega


def cycleCharge {V : Type} {B : V → V → Prop} {m : Nat}
    (charge : V → V → V → Nat) (c : ClosedSeq V B m) : Nat :=
  ((List.range m).map (fun j => charge (c.x (cycPrev m j)) (c.x j)
    (c.x (cycNext m j)))).sum

theorem Projection.chargeToBase {A V : Type} {R : A → A → Prop}
    {B : V → V → Prop} {n : Nat} {x : Nat → A} {f : A → V}
    (p : Projection (n := n) x f R B) (charge : V → V → V → Nat) :
    cycleCharge charge p.toBase =
      ((List.range p.seg.m).map (fun j =>
        charge (f (x (p.seg.pos (cycPrev p.seg.m j))))
          (f (x (p.seg.pos j))) (f (x (p.seg.pos (cycNext p.seg.m j)))))).sum := by
  unfold cycleCharge
  congr 1
  apply List.map_congr_left
  intro j hj
  have h := List.mem_range.mp hj
  have hprev := cycPrev_lt h
  have hnext := cycNext_lt (n := p.seg.m) (i := j) p.seg.nonempty
  simp [Projection.toBase, finToClosed, h, hprev, hnext]

theorem crossCycle_charge_lower_bound
    {A V : Type} {R : A → A → Prop} {B : V → V → Prop} {n g : Nat}
    (c : ClosedSeq A R n) (f : A → V) (D : A → A → Nat)
    (charge : V → V → V → Nat)
    (hex : ∃ i, i < n ∧ f (c.x i) ≠ f (c.x (i+1)))
    (hdegree : AtMostThree B) (hsymm : ∀ {a b}, B a b → B b a)
    (hirr : ∀ a, ¬ B a a)
    (hbase : ∀ {a b}, R a b → f a ≠ f b → B (f a) (f b))
    (hunique : ∀ {a b z w}, R a b → R z w → f a ≠ f b →
      SameEdge (f a) (f b) (f z) (f w) → SameEdge a b z w)
    (hweight : ∀ {m} (b : ClosedSeq V B m), g ≤ cycleCharge charge b)
    (hzero : ∀ a, D a a = 0)
    (hstep : ∀ {a b d}, f a = f b → f b = f d → R b d → D a d ≤ D a b + 1)
    (hports : ∀ {a b d e : A}, R a b → R d e → f a ≠ f b → f d ≠ f e →
      f b = f d → f a ≠ f e → charge (f a) (f b) (f e) ≤ D b d + 1) :
    g ≤ n := by
  obtain ⟨k,hk,hcross⟩ := hex
  let d := c.rotate (cycNext n k) (cycNext_lt (by omega))
  have hcut : f (d.x (n-1)) ≠ f (d.x n) := c.rotate_cut f hk hcross
  obtain ⟨p⟩ := project_cutCycle d f hcut hdegree (fun {_ _} => hsymm) hirr
    (fun {_ _} => hbase) (fun {_ _ _ _} => hunique)
  have h := hweight p.toBase
  rw [p.chargeToBase charge] at h
  exact Nat.le_trans h (p.weightedBudget d f D charge hzero (fun {_ _ _} => hstep)
    (fun {_ _ _ _} => hports))

#print axioms crossCycle_charge_lower_bound
end EG64
