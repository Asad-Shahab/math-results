import MixedCharge
namespace F614040

structure Half where
  dest : Nat
  fst : Nat
  prev : Nat
  cost : Nat

def tailCost (x : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => chargeRaw (x 0) (x 1) (x 2) + tailCost (fun i => x (i+1)) k

theorem tailLower (x : Nat → Nat) (k : Nat) : 3*k ≤ tailCost x k := by
  induction k generalizing x with
  | zero => simp [tailCost]
  | succ k ih =>
    have l := chargeLower (x 0) (x 1) (x 2)
    have r := ih (fun i => x (i+1))
    simp only [tailCost]
    omega

def grow (r limit fst : Nat) : Nat → Nat → Nat → Nat → List Half
  | 0, p, u, c => if c ≤ limit then [⟨u,fst,p,c⟩] else []
  | d+1, p, u, c =>
    if c + 3*(d+1) > limit then [] else
      (nbr u).flatMap (fun v =>
        if r < v ∧ v ≠ p then grow r limit fst d u v (c+chargeRaw p u v) else [])

theorem growSound (r lim fst d c : Nat) (x : Nat → Nat)
    (he : ∀ i, i < d → x (i+2) ∈ nbr (x (i+1)))
    (hr : ∀ i, i < d → r < x (i+2))
    (hn : ∀ i, i < d → x (i+2) ≠ x i)
    (hc : c+tailCost x d ≤ lim) :
    (⟨x (d+1),fst,x d,c+tailCost x d⟩ : Half) ∈ grow r lim fst d (x 0) (x 1) c := by
  induction d generalizing x c with
  | zero => simpa [grow,tailCost] using hc
  | succ d ih =>
    have keep : ¬ (c+3*(d+1)>lim) := by
      have h := tailLower x (d+1)
      omega
    rw [grow,if_neg keep]
    apply List.mem_flatMap.mpr
    refine ⟨x 2, he 0 (by omega), ?_⟩
    rw [if_pos ⟨hr 0 (by omega),hn 0 (by omega)⟩]
    have hcost : (c+chargeRaw (x 0) (x 1) (x 2))+tailCost (fun i => x (i+1)) d ≤ lim := by
      simpa only [tailCost,Nat.add_assoc] using hc
    have use := ih (c+chargeRaw (x 0) (x 1) (x 2)) (fun i => x (i+1))
      (fun i hi => he (i+1) (by omega))
      (fun i hi => hr (i+1) (by omega))
      (fun i hi => hn (i+1) (by omega)) hcost
    simpa only [tailCost,Nat.add_assoc] using use

def halves (r d lim : Nat) : List Half :=
  (nbr r).flatMap (fun u => if r < u then grow r lim u d r u 0 else [])

theorem halvesSound (r d lim : Nat) (x : Nat → Nat) (start : x 0 = r)
    (he : ∀ i, i < d+1 → x (i+1) ∈ nbr (x i))
    (hr : ∀ i, i < d+1 → r < x (i+1))
    (hn : ∀ i, i < d → x (i+2) ≠ x i)
    (hc : tailCost x d ≤ lim) :
    (⟨x (d+1),x 1,x d,tailCost x d⟩ : Half) ∈ halves r d lim := by
  unfold halves
  apply List.mem_flatMap.mpr
  have first := he 0 (by omega)
  rw [start] at first
  refine ⟨x 1,first,?_⟩
  rw [if_pos (hr 0 (by omega)),←start]
  simpa only [Nat.zero_add, ←start] using growSound r lim (x 1) d 0 x
    (fun i hi => he (i+1) (by omega))
    (fun i hi => hr (i+1) (by omega)) hn (by simpa using hc)

def pairCharge (r : Nat) (a b : Half) : Nat :=
  a.cost+b.cost+chargeRaw a.fst r b.fst+chargeRaw a.prev a.dest b.prev

def Compat (a b : Half) : Prop := a.dest=b.dest ∧ a.fst≠b.fst ∧ a.prev≠b.prev
instance (a b : Half) : Decidable (Compat a b) :=
  inferInstanceAs (Decidable (a.dest=b.dest ∧ a.fst≠b.fst ∧ a.prev≠b.prev))

theorem pairSymm (r : Nat) (a b : Half) (h : a.dest = b.dest) :
    pairCharge r a b = pairCharge r b a := by
  unfold pairCharge
  rw [h,chargeSymm a.fst r b.fst,chargeSymm a.prev b.dest b.prev,Nat.add_comm a.cost b.cost]

def checkPairs (r : Nat) : List Half → Bool
  | [] => true
  | a::as => as.all (fun b => if Compat a b then decide (65 ≤ pairCharge r a b) else true)
             && checkPairs r as

theorem checkPairsSound (r : Nat) (ls : List Half) (h : checkPairs r ls = true)
    (a b : Half) (ha : a ∈ ls) (hb : b ∈ ls) (hp : Compat a b) :
    65 ≤ pairCharge r a b := by
  induction ls with
  | nil => simp at ha
  | cons t ts ih =>
    have hh := Bool.and_eq_true_iff.mp h
    rcases List.mem_cons.mp ha with q|q <;> rcases List.mem_cons.mp hb with w|w
    · subst a; subst b; exact (hp.2.1 rfl).elim
    · subst a
      have h' := (List.all_eq_true.mp hh.1) b w
      rw [if_pos hp] at h'
      exact of_decide_eq_true h'
    · subst b
      have h' := (List.all_eq_true.mp hh.1) a q
      have hp' : Compat t a := ⟨hp.1.symm,hp.2.1.symm,hp.2.2.symm⟩
      rw [if_pos hp'] at h'
      rw [pairSymm r a t hp.1]
      exact of_decide_eq_true h'
    · exact ih hh.2 q w

def bucket (i : Nat) (b : Bool) (l : List Half) : List Half :=
  l.filter (fun a => a.dest.testBit i == b)

def checkBuckets (r : Nat) : Nat → List Half → Bool
  | 0, l => checkPairs r l
  | _, [] => true
  | _, [_] => true
  | i+1, a::b::l => checkBuckets r i (bucket i false (a::b::l))
                     && checkBuckets r i (bucket i true (a::b::l))

theorem checkBucketsSound (r i : Nat) (ls : List Half) (h : checkBuckets r i ls = true)
    (a b : Half) (ha : a ∈ ls) (hb : b ∈ ls) (hp : Compat a b) :
    65 ≤ pairCharge r a b := by
  induction i generalizing ls with
  | zero => exact checkPairsSound r ls h a b ha hb hp
  | succ i ih =>
    cases ls with
    | nil => simp at ha
    | cons x xs =>
      cases xs with
      | nil =>
        have ha' : a = x := by simpa using ha
        have hb' : b = x := by simpa using hb
        exact (hp.2.1 (congrArg Half.fst (ha'.trans hb'.symm))).elim
      | cons y ys =>
        have xy := Bool.and_eq_true_iff.mp h
        cases ht : a.dest.testBit i with
        | false =>
          exact ih _ xy.1 (List.mem_filter.mpr ⟨ha,by simpa [ht]⟩)
            (List.mem_filter.mpr ⟨hb,by simpa [←hp.1,ht]⟩)
        | true =>
          exact ih _ xy.2 (List.mem_filter.mpr ⟨ha,by simpa [ht]⟩)
            (List.mem_filter.mpr ⟨hb,by simpa [←hp.1,ht]⟩)

def checkHalves (r d : Nat) : Bool := checkBuckets r 10 (halves r d (58-3*d))

theorem joinedCost (r d : Nat) (a b : Half) (ha : 3*d ≤ a.cost) (hb : 3*d ≤ b.cost)
    (H : checkHalves r d = true)
    (al : a.cost ≤ 58-3*d → a ∈ halves r d (58-3*d))
    (bl : b.cost ≤ 58-3*d → b ∈ halves r d (58-3*d))
    (compat : Compat a b) : 65 ≤ pairCharge r a b := by
  by_cases h : 65 ≤ pairCharge r a b
  · exact h
  · have x := chargeLower a.fst r b.fst
    have y := chargeLower a.prev a.dest b.prev
    unfold pairCharge at h
    exact checkBucketsSound r 10 _ H a b (al (by omega)) (bl (by omega)) compat

#print axioms joinedCost
end F614040
