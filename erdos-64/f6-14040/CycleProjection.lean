import Lean

namespace EG64

def AtMostThree {V : Type} (R : V → V → Prop) :=
  ∀ v a b c d, R v a → R v b → R v c → R v d →
    a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d

def SameEdge {V : Type} (a b c d : V) : Prop :=
  (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- A cubic (or subcubic) graph has no vertex-repeating closed trail with
distinct undirected edges. The index permutation describes cyclic order. -/
theorem closedTrail_injective {I V : Type} {R : V → V → Prop}
    (hdegree : AtMostThree R) (hsymm : ∀ {a b}, R a b → R b a)
    (hirr : ∀ a, ¬ R a a)
    (v : I → V) (next prev : I → I)
    (hnp : ∀ i, next (prev i) = i)
    (hedge : ∀ i, R (v i) (v (next i)))
    (htrail : ∀ i j, SameEdge (v i) (v (next i)) (v j) (v (next j)) → i = j) :
    ∀ i j, v i = v j → i = j := by
  intro i j hij
  classical
  by_cases hh : i = j
  · exact hh
  exfalso
  have hne := hh
  have hip : R (v (prev i)) (v i) := by simpa [hnp] using hedge (prev i)
  have hjp : R (v (prev j)) (v j) := by simpa [hnp] using hedge (prev j)
  have hi : R (v i) (v (next i)) := hedge i
  have hj : R (v j) (v (next j)) := hedge j
  have hjp' : R (v i) (v (prev j)) := by rw [hij]; exact hsymm hjp
  have hj' : R (v i) (v (next j)) := by rw [hij]; exact hj
  have nip : prev i ≠ i := by
    intro h
    rw [h] at hip
    exact hirr _ hip
  have njp : prev j ≠ j := by
    intro h
    rw [h] at hjp
    exact hirr _ hjp
  have nipj : prev i ≠ j := by
    intro h
    rw [h, hij] at hip
    exact hirr _ hip
  have njpi : prev j ≠ i := by
    intro h
    rw [h, ← hij] at hjp
    exact hirr _ hjp
  have npp : prev i ≠ prev j := by
    intro h
    apply hne
    exact (hnp i).symm.trans ((congrArg next h).trans (hnp j))
  rcases hdegree (v i) (v (prev i)) (v (next i)) (v (prev j)) (v (next j))
    (hsymm hip) hi hjp' hj' with h | h | h | h | h | h
  · apply nip
    exact htrail (prev i) i (.inr ⟨h, by simp [hnp]⟩)
  · apply npp
    exact htrail (prev i) (prev j) (.inl ⟨h, by simpa [hnp] using hij⟩)
  · apply nipj
    exact htrail (prev i) j (.inr ⟨h, by simpa [hnp] using hij⟩)
  · apply njpi
    exact htrail (prev j) i (.inr ⟨h.symm, by simpa [hnp] using hij.symm⟩)
  · apply hne
    exact htrail i j (.inl ⟨hij, h⟩)
  · apply njp
    exact htrail (prev j) j (.inr ⟨h, by simp [hnp]⟩)


/-- Start and end are forced sentinels; interior sentinels are exactly the cuts. -/
structure Segments (n : Nat) (P : Nat → Prop) where
  m : Nat
  pos : Nat → Nat
  nonempty : 0 < m
  first : pos 0 = 0
  last : pos m = n
  inc : ∀ j, j < m → pos j < pos (j+1)
  cut : ∀ j, 0 < j → j < m → P (pos j)
  gap : ∀ j i, j < m → pos j < i → i < pos (j+1) → ¬ P i

theorem Segments.strict {n P} (s : Segments n P) :
    ∀ {i j}, i < j → j ≤ s.m → s.pos i < s.pos j := by
  intro i j
  induction j with
  | zero => omega
  | succ j ih =>
    intro hij hj
    by_cases e : i = j
    · subst i
      exact s.inc _ (by omega)
    · have h1 := ih (by omega) (by omega)
      have h2 := s.inc j (by omega)
      omega

theorem Segments.le {n P} (s : Segments n P) {i j} (hij : i ≤ j) (hj : j ≤ s.m) :
    s.pos i ≤ s.pos j := by
  by_cases h : i = j
  · subst i; exact Nat.le_refl _
  · exact Nat.le_of_lt (s.strict (by omega) hj)

theorem segments_exists (P : Nat → Prop) (n : Nat) (hn : 0 < n) :
    Nonempty (Segments n P) := by
  classical
  cases n with
  | zero => omega
  | succ n =>
    clear hn
    induction n with
    | zero =>
      refine ⟨⟨1, fun j => j, by omega, rfl, rfl, ?_, ?_, ?_⟩⟩
      · intro j hj; omega
      · intro j h0 hj; omega
      · intro j i hj hi hi'; omega
    | succ n ih =>
      obtain ⟨s⟩ := ih
      by_cases h : P (n+1)
      · let pos := fun j => if j ≤ s.m then s.pos j else n+2
        refine ⟨⟨s.m+1, pos, by omega, ?_, ?_, ?_, ?_, ?_⟩⟩
        · simpa [pos] using s.first
        · simp [pos, show ¬ s.m+1 ≤ s.m by omega]
        · intro j hj
          by_cases e : j < s.m
          · have h1 : j ≤ s.m := by omega
            have h2 : j+1 ≤ s.m := by omega
            simpa [pos,h1,h2] using s.inc j e
          · have eq : j = s.m := by omega
            subst j
            simp [pos,s.last, show ¬ s.m+1 ≤ s.m by omega]
        · intro j h0 hj
          by_cases e : j < s.m
          · have h1 : j ≤ s.m := by omega
            simpa [pos,h1] using s.cut j h0 e
          · have eq : j = s.m := by omega
            subst j
            simpa [pos,s.last] using h
        · intro j i hj hi hi'
          by_cases e : j < s.m
          · have h1 : j ≤ s.m := by omega
            have h2 : j+1 ≤ s.m := by omega
            exact s.gap j i e (by simpa [pos,h1] using hi) (by simpa [pos,h2] using hi')
          · have eq : j = s.m := by omega
            subst j
            simp [pos,s.last, show ¬ s.m+1 ≤ s.m by omega] at hi hi'
            omega
      · let pos := fun j => if j < s.m then s.pos j else n+2
        refine ⟨⟨s.m, pos, s.nonempty, ?_, ?_, ?_, ?_, ?_⟩⟩
        · simpa [pos,s.nonempty] using s.first
        · simp [pos]
        · intro j hj
          by_cases e : j+1 < s.m
          · simpa [pos,hj,e] using s.inc j hj
          · have eq : j+1 = s.m := by omega
            have hj' := s.inc j hj
            rw [eq,s.last] at hj'
            simpa [pos,hj,e] using (show s.pos j < n+2 by omega)
        · intro j h0 hj
          simpa [pos,hj] using s.cut j h0 hj
        · intro j i hj hi hi'
          have hi0 : s.pos j < i := by simpa [pos,hj] using hi
          by_cases e : j+1 < s.m
          · exact s.gap j i hj hi0 (by simpa [pos,e] using hi')
          · have eq : j+1 = s.m := by omega
            have hin : i < n+2 := by simpa [pos,e] using hi'
            by_cases eqi : i = n+1
            · subst i; exact h
            · exact s.gap j i hj hi0 (by rw [eq,s.last]; omega)


def cycNext (n i : Nat) : Nat := if i+1 < n then i+1 else 0
def cycPrev (n i : Nat) : Nat := if i = 0 then n-1 else i-1

theorem cycNext_lt {n i : Nat} (hn : 0 < n) : cycNext n i < n := by
  unfold cycNext
  split <;> omega

theorem cycPrev_lt {n i : Nat} (hi : i < n) : cycPrev n i < n := by
  unfold cycPrev
  split <;> omega

theorem cyc_next_prev {n i : Nat} (hi : i < n) :
    cycNext n (cycPrev n i) = i := by
  unfold cycPrev
  split
  all_goals unfold cycNext; split <;> omega

theorem cyc_prev_next {n i : Nat} (hi : i < n) :
    cycPrev n (cycNext n i) = i := by
  unfold cycNext
  split
  all_goals unfold cycPrev; split <;> omega

theorem cyc_not_two {n i : Nat} (hn : 3 ≤ n) (hi : i < n) :
    cycNext n (cycNext n i) ≠ i := by
  unfold cycNext
  split
  all_goals split <;> omega

theorem closedIdxEdge_injective {A : Type} {n : Nat}
    (hn : 3 ≤ n) (x : Nat → A) (hclose : x n = x 0)
    (hinj : ∀ i j, i < n → j < n → x i = x j → i = j)
    {i j : Nat} (hi : i < n) (hj : j < n) :
    SameEdge (x i) (x (i+1)) (x j) (x (j+1)) → i = j := by
  have wrap (k : Nat) (hk : k < n) : x (k+1) = x (cycNext n k) := by
    unfold cycNext
    split
    · rfl
    · have eq : k+1 = n := by omega
      rw [eq,hclose]
  rintro (⟨h,_⟩ | ⟨h₁,h₂⟩)
  · exact hinj i j hi hj h
  · rw [wrap j hj] at h₁
    rw [wrap i hi] at h₂
    have e₁ := hinj i (cycNext n j) hi (cycNext_lt (by omega)) h₁
    have e₂ := hinj (cycNext n i) j (cycNext_lt (by omega)) hj h₂
    exact False.elim ((cyc_not_two hn hi) (by rw [e₂, ← e₁]))

theorem Segments.constantRun {A V : Type} {n : Nat} (x : Nat → A) (f : A → V)
    (s : Segments n (fun i => f (x (i-1)) ≠ f (x i)))
    {j : Nat} (hj : j < s.m) :
    ∀ i, s.pos j ≤ i → i < s.pos (j+1) → f (x (s.pos j)) = f (x i) := by
  classical
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro h₁ h₂
    by_cases e : i = s.pos j
    · rw [e]
    · have gap := s.gap j i hj (by omega) h₂
      have hh : f (x (i-1)) = f (x i) := Classical.byContradiction gap
      exact (ih (i-1) (by omega) (by omega) (by omega)).trans hh

theorem Segments.sumBudget {n P} (s : Segments n P)
    (cost : Nat → Nat)
    (hc : ∀ j, j < s.m → cost j ≤ s.pos (j+1) - s.pos j) :
    ((List.range s.m).map cost).sum ≤ n := by
  have H : ∀ k, k ≤ s.m → ((List.range k).map cost).sum ≤ s.pos k := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      have h₁ := ih (by omega)
      have h₂ := hc k (by omega)
      have hinc := s.inc k (by omega)
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      omega
  have h := H s.m (Nat.le_refl _)
  exact Nat.le_trans h (Nat.le_of_eq s.last)


def Segments.liftTail {n P} (s : Segments n P) (j : Fin s.m) := s.pos (j.val+1)-1

theorem Segments.liftTail_lt {n P} (s : Segments n P) (j : Fin s.m) :
    s.liftTail j < n := by
  have hp := s.le (show j.val+1 ≤ s.m by omega) (Nat.le_refl _)
  have hi := s.inc j.val j.isLt
  rw [s.last] at hp
  unfold liftTail
  omega

theorem Segments.liftTail_succ {n P} (s : Segments n P) (j : Fin s.m) :
    s.liftTail j + 1 = s.pos (j.val+1) := by
  have hi := s.inc j.val j.isLt
  unfold liftTail
  omega

theorem Segments.liftTail_inj {n P} (s : Segments n P) (i j : Fin s.m)
    (h : s.liftTail i = s.liftTail j) : i = j := by
  have he := congrArg (·+1) h
  rw [s.liftTail_succ, s.liftTail_succ] at he
  apply Fin.eq_of_val_eq
  cases Nat.lt_trichotomy i.val j.val with
  | inl hh =>
    have hlt := s.strict (show i.val+1 < j.val+1 by omega) (by omega)
    omega
  | inr hh =>
    cases hh with
    | inl e => exact e
    | inr lt =>
      have hlt := s.strict (show j.val+1 < i.val+1 by omega) (by omega)
      omega

def nextFin {m} (i : Fin m) : Fin m :=
  ⟨cycNext m i.val, cycNext_lt (by have := i.isLt; omega)⟩

def prevFin {m} (i : Fin m) : Fin m :=
  ⟨cycPrev m i.val, cycPrev_lt i.isLt⟩

theorem nextFin_prev {m} (i : Fin m) : nextFin (prevFin i) = i :=
  Fin.eq_of_val_eq (cyc_next_prev i.isLt)

theorem prevFin_next {m} (i : Fin m) : prevFin (nextFin i) = i :=
  Fin.eq_of_val_eq (cyc_prev_next i.isLt)

structure ClosedSeq (A : Type) (R : A → A → Prop) (n : Nat) where
  x : Nat → A
  lengthAtLeastThree : 3 ≤ n
  close : x n = x 0
  injective : ∀ i j, i < n → j < n → x i = x j → i = j
  adjacent : ∀ i, i < n → R (x i) (x (i+1))

structure Projection {A V : Type} {n : Nat} (x : Nat → A) (f : A → V)
    (R : A → A → Prop) (B : V → V → Prop) where
  seg : Segments n (fun i => f (x (i-1)) ≠ f (x i))
  endLabel : ∀ j : Fin seg.m, f (x (seg.pos j.val)) = f (x (seg.liftTail j))
  nextLabel : ∀ j : Fin seg.m, f (x (seg.pos (nextFin j).val)) = f (x (seg.liftTail j+1))
  crosses : ∀ j : Fin seg.m, f (x (seg.liftTail j)) ≠ f (x (seg.liftTail j+1))
  adjacent : ∀ j : Fin seg.m, B (f (x (seg.pos j.val))) (f (x (seg.pos (nextFin j).val)))
  trail : ∀ i j : Fin seg.m,
    SameEdge (f (x (seg.pos i.val))) (f (x (seg.pos (nextFin i).val)))
             (f (x (seg.pos j.val))) (f (x (seg.pos (nextFin j).val))) → i = j
  injective : ∀ i j : Fin seg.m, f (x (seg.pos i.val)) = f (x (seg.pos j.val)) → i = j
  m_ge_three : 3 ≤ seg.m

/-- Normalize a lifted cycle so its closing edge crosses between fibers.
Its projected cycle is then exactly the list of consecutive fiber blocks. -/
theorem project_cutCycle {A V : Type} {R : A → A → Prop} {B : V → V → Prop} {n : Nat}
    (c : ClosedSeq A R n) (f : A → V)
    (hcut : f (c.x (n-1)) ≠ f (c.x n))
    (hdegree : AtMostThree B) (hsymm : ∀ {a b}, B a b → B b a)
    (hirr : ∀ a, ¬ B a a)
    (hbase : ∀ {a b}, R a b → f a ≠ f b → B (f a) (f b))
    (hunique : ∀ {a b u w}, R a b → R u w → f a ≠ f b →
      SameEdge (f a) (f b) (f u) (f w) → SameEdge a b u w) :
    Nonempty (Projection (n := n) c.x f R B) := by
  obtain ⟨s⟩ := segments_exists (fun i => f (c.x (i-1)) ≠ f (c.x i)) n (by have := c.lengthAtLeastThree; omega)
  let v : Fin s.m → V := fun j => f (c.x (s.pos j.val))
  have en (j : Fin s.m) : v j = f (c.x (s.liftTail j)) := by
    have hi := s.inc j.val j.isLt
    exact s.constantRun c.x f j.isLt _ (by unfold Segments.liftTail; omega)
      (by unfold Segments.liftTail; omega)
  have nxt (j : Fin s.m) : v (nextFin j) = f (c.x (s.liftTail j+1)) := by
    rw [s.liftTail_succ]
    change f (c.x (s.pos (cycNext s.m j.val))) = f (c.x (s.pos (j.val+1)))
    unfold cycNext
    split
    · rfl
    · have hj := j.isLt
      have e : j.val+1 = s.m := by omega
      rw [e,s.last,s.first,c.close]
  have cros (j : Fin s.m) : f (c.x (s.liftTail j)) ≠ f (c.x (s.liftTail j+1)) := by
    by_cases h : j.val+1 < s.m
    · have hcut' := s.cut (j.val+1) (by omega) h
      rw [s.liftTail_succ]
      exact hcut'
    · have e : j.val+1 = s.m := by have := j.isLt; omega
      rw [s.liftTail_succ,e,s.last]
      have ht : s.liftTail j = n-1 := by
        unfold Segments.liftTail
        rw [e,s.last]
      rw [ht]
      exact hcut
  have adj (j : Fin s.m) : B (v j) (v (nextFin j)) := by
    rw [en j,nxt j]
    exact hbase (c.adjacent _ (s.liftTail_lt j)) (cros j)
  have tr (i j : Fin s.m) : SameEdge (v i) (v (nextFin i)) (v j) (v (nextFin j)) → i = j := by
    intro h
    rw [en i,nxt i,en j,nxt j] at h
    have ee := hunique (c.adjacent _ (s.liftTail_lt i)) (c.adjacent _ (s.liftTail_lt j)) (cros i) h
    exact s.liftTail_inj i j (closedIdxEdge_injective c.lengthAtLeastThree c.x c.close
      c.injective (s.liftTail_lt i) (s.liftTail_lt j) ee)
  have hh := closedTrail_injective hdegree (fun {_ _} => hsymm) hirr v nextFin prevFin nextFin_prev adj tr
  have three : 3 ≤ s.m := by
    classical
    by_cases H : 3 ≤ s.m
    · exact H
    have hp := s.nonempty
    have oneOrTwo : s.m = 1 ∨ s.m = 2 := by omega
    rcases oneOrTwo with h | h
    · let i : Fin s.m := ⟨0, hp⟩
      have eq : nextFin i = i := by
        apply Fin.eq_of_val_eq
        change cycNext s.m 0 = 0
        simp [cycNext,h]
      have ac := adj i
      rw [eq] at ac
      exact False.elim (hirr _ ac)
    · let i : Fin s.m := ⟨0, hp⟩
      let j : Fin s.m := ⟨1, by omega⟩
      have e₁ : nextFin i = j := by
        apply Fin.eq_of_val_eq
        change cycNext s.m 0 = 1
        simp [cycNext,h]
      have e₂ : nextFin j = i := by
        apply Fin.eq_of_val_eq
        change cycNext s.m 1 = 0
        simp [cycNext,h]
      have e := tr i j (.inr ⟨congrArg v e₂.symm,congrArg v e₁⟩)
      have ev := congrArg Fin.val e
      change 0 = 1 at ev
      omega
  exact ⟨⟨s,en,nxt,cros,adj,tr,hh,three⟩⟩

end EG64
