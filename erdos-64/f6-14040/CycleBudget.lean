import CycleProjection

namespace EG64

theorem Projection.prev_start {A V : Type} {R : A → A → Prop}
    {B : V → V → Prop} {n : Nat} (c : ClosedSeq A R n) (f : A → V)
    (p : Projection (n := n) c.x f R B) (j : Fin p.seg.m) :
    c.x (p.seg.liftTail (prevFin j)+1) = c.x (p.seg.pos j.val) := by
  rw [p.seg.liftTail_succ]
  change c.x (p.seg.pos (cycPrev p.seg.m j.val + 1)) = c.x (p.seg.pos j.val)
  unfold cycPrev
  split
  · rename_i h
    have e : p.seg.m - 1 + 1 = p.seg.m := by have := p.seg.nonempty; omega
    rw [e,p.seg.last,h,p.seg.first,c.close]
  · rename_i h
    have e : j.val - 1 + 1 = j.val := by omega
    rw [e]

theorem Projection.runDistance {A V : Type} {n : Nat} {R : A → A → Prop}
    {B : V → V → Prop} (c : ClosedSeq A R n) (f : A → V)
    (p : Projection (n := n) c.x f R B) (D : A → A → Nat)
    (hzero : ∀ a, D a a = 0)
    (hstep : ∀ {a b d}, f a = f b → f b = f d → R b d → D a d ≤ D a b + 1)
    (j : Fin p.seg.m) :
    D (c.x (p.seg.pos j.val)) (c.x (p.seg.liftTail j)) ≤
      p.seg.liftTail j - p.seg.pos j.val := by
  have aux : ∀ k, p.seg.pos j.val ≤ k → k ≤ p.seg.liftTail j →
      D (c.x (p.seg.pos j.val)) (c.x k) ≤ k-p.seg.pos j.val := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro h₁ h₂
      by_cases h : k = p.seg.pos j.val
      · simp [h,hzero]
      · have ht := p.seg.liftTail_succ j
        have he₁ := p.seg.constantRun c.x f j.isLt (k-1) (by omega) (by omega)
        have he₂ := p.seg.constantRun c.x f j.isLt k h₁ (by omega)
        have hk := p.seg.liftTail_lt j
        have hd := hstep he₁ (he₁.symm.trans he₂)
          (show R (c.x (k-1)) (c.x k) by
            have ha := c.adjacent (k-1) (by omega)
            have eq : k-1+1 = k := by omega
            rwa [eq] at ha)
        have hprev := ih (k-1) (by omega) (by omega) (by omega)
        omega
  have ht := p.seg.liftTail_succ j
  have hi := p.seg.inc j.val j.isLt
  exact aux _ (by omega) (Nat.le_refl _)

noncomputable def escapeIndicator {V : Type} (u : V → V) (prev cur next : V) : Nat :=
  open Classical in if u cur ≠ prev ∧ u cur ≠ next then 1 else 0

theorem escapeIndicator_bound {V : Type} (u : V → V) (a b d : V) :
    escapeIndicator u a b d ≤ 1 := by
  rw [escapeIndicator]
  split <;> omega

theorem addBaseCost (m : Nat) (escape : Nat → Nat) :
    ((List.range m).map (fun j => 4+2*escape j)).sum =
      4*m + 2*((List.range m).map escape).sum := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [List.range_succ,List.map_append,List.map_cons,List.map_nil,
      List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero]
    omega

/-- Length is at least four times the base cycle length plus twice the
number of ports avoided by the base cycle, provided the crossing-port
lower bounds (three ordinarily, five at an escape) are certified by D. -/
theorem Projection.lengthBudget {A V : Type} {n : Nat} {R : A → A → Prop}
    {B : V → V → Prop} (c : ClosedSeq A R n) (f : A → V)
    (p : Projection (n := n) c.x f R B) (D : A → A → Nat) (u : V → V)
    (hzero : ∀ a, D a a = 0)
    (hstep : ∀ {a b d}, f a = f b → f b = f d → R b d → D a d ≤ D a b + 1)
    (hports : ∀ {a b d e : A}, R a b → R d e → f a ≠ f b → f d ≠ f e →
      f b = f d → f a ≠ f e →
      3+2*escapeIndicator u (f a) (f b) (f e) ≤ D b d) :
    let m := p.seg.m
    let v := fun j => f (c.x (p.seg.pos j))
    4*m+2*((List.range m).map (fun j =>
      escapeIndicator u (v (cycPrev m j)) (v j) (v (cycNext m j)))).sum ≤ n := by
  dsimp only
  let v := fun j => f (c.x (p.seg.pos j))
  let e := fun j => escapeIndicator u (v (cycPrev p.seg.m j)) (v j) (v (cycNext p.seg.m j))
  change 4*p.seg.m+2*((List.range p.seg.m).map e).sum ≤ n
  rw [← addBaseCost]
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
  change 4+2*escapeIndicator u
    (v (cycPrev p.seg.m j)) (f b) (v (cycNext p.seg.m j)) ≤ _
  rw [hl,hr]
  have hpos := p.seg.inc j hj
  change D b d ≤ p.seg.liftTail i - p.seg.pos j at ub
  change p.seg.liftTail i+1 = p.seg.pos (j+1) at ht
  omega

end EG64
