import Lean

namespace ReverseResidue

/-- A profile in the reverse complement reduction. The two high counts refer
to degrees D and D-1. The low count and sum refer to positive degrees < D-1. -/
structure Profile where
  top : Nat
  next : Nat
  count : Nat
  total : Nat
deriving DecidableEq

/-- Reverse steps once the first top entry exists. Every increment targets a
next-level entry, and a high center requires that no low entry exists. -/
inductive Step (D : Nat) : Profile → Profile → Prop where
  | low {t b c s k : Nat} (hk : 0 < k) (hb : k ≤ b) (hl : k + 1 < D) :
      Step D ⟨t,b,c,s⟩ ⟨t+k,b-k,c+1,s+k⟩
  | next {t b : Nat} (h : D-1 ≤ b) :
      Step D ⟨t,b,0,0⟩ ⟨t+(D-1),b-(D-1)+1,0,0⟩
  | top {t b : Nat} (h : D ≤ b) :
      Step D ⟨t,b,0,0⟩ ⟨t+D+1,b-D,0,0⟩

inductive Reach (D : Nat) (p : Profile) : Profile → Prop where
  | refl : Reach D p p
  | step {q r} : Reach D p q → Step D q r → Reach D p r

def LowCone (origin p : Profile) : Prop :=
  origin.top + origin.next = p.top + p.next ∧
  origin.total + origin.next = p.total + p.next ∧
  origin.count ≤ p.count ∧
  p.total ≤ origin.total + origin.next ∧
  p.count ≤ p.total ∧ origin.total ≤ p.total

theorem LowCone.refl {p : Profile} (h : p.count ≤ p.total) : LowCone p p := by
  exact ⟨rfl,rfl,Nat.le_refl _,Nat.le_add_right _ _,h,Nat.le_refl _⟩

theorem LowCone.push {t b c s k : Nat} {o : Profile}
    (h : LowCone o ⟨t,b,c,s⟩) (hk : 0 < k) (hb : k ≤ b) :
    LowCone o ⟨t+k,b-k,c+1,s+k⟩ := by
  rcases h with ⟨h1,h2,h3,h4,h5,h6⟩
  simp only [LowCone] at *
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem positive_low_closed {D : Nat} {p q : Profile}
    (hp : 0 < p.count) (hle : p.count ≤ p.total)
    (h : Reach D p q) : LowCone p q := by
  induction h with
  | refl => exact .refl hle
  | step _ hs ih =>
    cases hs with
    | low hk hb hl => exact ih.push hk hb
    | next hv =>
      have hl := ih.2.2.1
      simp at hl
      omega
    | top hv =>
      have hl := ih.2.2.1
      simp at hl
      omega

theorem no_next_entries {D t : Nat} (hD : 2 ≤ D)
    {q : Profile} (h : Reach D ⟨t,0,0,0⟩ q) : q = ⟨t,0,0,0⟩ := by
  induction h with
  | refl => rfl
  | step _ hs ih =>
    subst ih
    cases hs with
    | low hk hb hl => omega
    | next hv => omega
    | top hv => omega

/-- Once the available count is already below D-1, all later steps are low. -/
theorem scarce_next {D : Nat} {p q : Profile}
    (hp : p.next + 1 < D) (hle : p.count ≤ p.total)
    (h : Reach D p q) : LowCone p q := by
  induction h with
  | refl => exact .refl hle
  | step _ hs ih =>
    cases hs with
    | low hk hb hl => exact ih.push hk hb
    | next hv =>
      have he := ih.2.1
      have hf := ih.2.2.2.2.2
      simp at he hf
      omega
    | top hv =>
      have he := ih.2.1
      have hf := ih.2.2.2.2.2
      simp at he hf
      omega

theorem after_first {D d : Nat} (hD : 4 ≤ D) (hd : 0 < d) (hdd : d ≤ D)
    {p : Profile}
    (hr : Reach D (if d = D then ⟨D+1,0,0,0⟩ else
        if d+1 = D then ⟨d,D-d+1,0,0⟩ else ⟨d,D-d,1,d⟩) p) :
    p = ⟨D+1,0,0,0⟩ ∨
    (p.top + p.next = D ∧ p.total = p.top) ∨
    (p.top + p.next = D+1 ∧ p.next + p.total = 2 ∧ p.count ≤ p.total) := by
  split at hr
  next he => exact Or.inl (no_next_entries (by omega) hr)
  next hn =>
    split at hr
    next he =>
      have hh : d = D-1 := by omega
      have hb : D-d+1 = 2 := by omega
      rw [hb, hh] at hr
      have hc := scarce_next (by change 2+1 < D; omega) (by change 0 ≤ 0; omega) hr
      rcases hc with ⟨h1,h2,_,_,h5,_⟩
      simp at h1 h2
      exact Or.inr (Or.inr ⟨by omega,by omega,h5⟩)
    next hn' =>
      have hc := positive_low_closed (by change 0 < 1; omega) (by change 1 ≤ d; omega) hr
      rcases hc with ⟨h1,h2,_,_,_⟩
      simp at h1 h2
      exact Or.inr (Or.inl ⟨by omega,by omega⟩)

/-- At D = 3 a final extra high step is possible only with one of two
exceptional profiles, which are excluded by a separate graph argument. -/
theorem three_after_next {p : Profile} (h : Reach 3 ⟨2,2,0,0⟩ p) :
    LowCone ⟨2,2,0,0⟩ p ∨ p = ⟨4,1,0,0⟩ ∨ p = ⟨5,0,1,1⟩ := by
  induction h with
  | refl => exact Or.inl (.refl (by decide))
  | step _ hs ih =>
    rcases ih with hcone | he | he
    · cases hs with
      | low hk hb hl => exact Or.inl (hcone.push hk hb)
      | next hnext =>
        rcases hcone with ⟨h1,h2,_,_,_⟩
        simp at h1 h2
        exact Or.inr (Or.inl (by congr 1 <;> omega))
      | top htop =>
        have he := hcone.2.1
        simp at he
        omega
    · subst he
      cases hs with
      | @low t b c s k hk hb hl =>
        have he : k = 1 := by omega
        subst k
        exact Or.inr (Or.inr rfl)
      | next hv => omega
      | top hv => omega
    · subst he
      cases hs with
      | low hk hb hl => omega

#print axioms after_first
#print axioms three_after_next

def lowTag (D : Nat) (a : Nat) : Bool := decide (0 < a ∧ a + 1 < D)
def profileOf (D : Nat) (l : List Nat) : Profile :=
  ⟨l.count D, l.count (D-1), (l.filter (lowTag D)).length, (l.filter (lowTag D)).sum⟩

theorem list_sum_perm {x y : List Nat} (h : x.Perm y) : x.sum = y.sum := by
  induction h with
  | nil => rfl
  | cons z _ ih => simp [ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem profileOf_perm {D : Nat} {x y : List Nat} (h : x.Perm y) :
    profileOf D x = profileOf D y := by
  unfold profileOf
  rw [h.count_eq D, h.count_eq (D-1),
    (h.filter (lowTag D)).length_eq, list_sum_perm (h.filter (lowTag D))]

/-- One inverse degree-list move, with the selected entries before increment. -/
def ListInv (D : Nat) (post pre : List Nat) : Prop :=
  ∃ inc rest : List Nat, 0 < inc.length ∧
    post.Perm (inc ++ rest) ∧ pre.Perm (inc.length :: inc.map Nat.succ ++ rest) ∧
    (∀ a ∈ pre, a ≤ D) ∧
    (∀ a ∈ inc, inc.length ≤ a+1) ∧
    (∀ b ∈ rest, inc.length ≤ b) ∧
    (∀ a ∈ inc, ∀ b ∈ rest, b ≤ a+1)

theorem profile_bridge {D : Nat} (hD : 3 ≤ D) {post pre : List Nat}
    (hd : D ∈ post) (h : ListInv D post pre) :
    Step D (profileOf D post) (profileOf D pre) := by
  obtain ⟨inc,rest,hk,hpost,hpre,hmax,hsmallI,hsmallR,hprior⟩ := h
  have hdrest : D ∈ rest := by
    rcases List.mem_append.mp (hpost.mem_iff.mp hd) with hx | hx
    · have hx' : D+1 ∈ pre := hpre.mem_iff.mpr (by
        exact List.mem_cons_of_mem _ (List.mem_append_left _
          (List.mem_map.mpr ⟨D,hx,rfl⟩)))
      have := hmax _ hx'
      omega
    · exact hx
  have hrepl : inc = List.replicate inc.length (D-1) := by
    apply List.eq_replicate_of_mem
    intro a ha
    have ha' : a+1 ∈ pre := hpre.mem_iff.mpr (by
      exact List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_map.mpr ⟨a,ha,rfl⟩)))
    have hu := hmax _ ha'
    have hl := hprior _ ha _ hdrest
    omega
  let k := inc.length
  have hr : inc = List.replicate k (D-1) := hrepl
  have hp' : post.Perm (List.replicate k (D-1) ++ rest) := by
    exact hpost.trans (by rw [hr])
  have hn' : pre.Perm (k :: List.replicate k D ++ rest) := by
    refine hpre.trans ?_
    change (k :: inc.map Nat.succ ++ rest).Perm _
    rw [hr,List.map_replicate]
    change (k :: List.replicate k (D-1+1) ++ rest).Perm _
    rw [show D-1+1 = D by omega]
  have hkd : k ≤ D := hmax k (hpre.mem_iff.mpr (List.mem_cons_self ..))
  have hdn : D-1 ≠ D := by omega
  have hdn' : D ≠ D-1 := Ne.symm hdn
  have hLowTop : lowTag D D = false := by unfold lowTag; simp
  have hLowNext : lowTag D (D-1) = false := by unfold lowTag; simp; omega
  have hpp : profileOf D post =
      ⟨rest.count D, k + rest.count (D-1), (rest.filter (lowTag D)).length,
        (rest.filter (lowTag D)).sum⟩ := by
    rw [profileOf_perm hp']
    simp [profileOf, List.count_append, List.count_replicate, hdn, hLowNext, List.filter_append]
  rw [hpp, profileOf_perm hn']
  by_cases eT : k = D
  · have no_low : rest.filter (lowTag D) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro x hx
      have h := hsmallR x hx
      unfold lowTag
      simp
      omega
    rw [eT,no_low]
    have ht := Step.top (D := D) (t := rest.count D)
      (b := D+rest.count (D-1)) (by omega)
    simpa [profileOf, List.count_append,List.count_replicate,List.filter_append,
      hdn',hLowTop,no_low,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc,
      Nat.add_sub_cancel_left] using ht
  by_cases eN : k = D - 1
  · have no_low : rest.filter (lowTag D) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro x hx
      have h := hsmallR x hx
      unfold lowTag
      simp
      omega
    rw [eN, no_low]
    have ht := Step.next (D := D) (t := rest.count D)
      (b := (D-1)+rest.count (D-1)) (by omega)
    simpa [profileOf, List.count_append,List.count_replicate,List.filter_append,
      hdn, hdn', hLowTop, hLowNext,no_low,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc,
      Nat.add_sub_cancel_left] using ht
  · have ltN : k + 1 < D := by omega
    have hkl : lowTag D k = true := by unfold lowTag; simp; exact ⟨hk,ltN⟩
    have hne : k ≠ D := eT
    have hnm : k ≠ D-1 := eN
    have ht := Step.low (D := D) (t := rest.count D)
      (b := k + rest.count (D-1))
      (c := (rest.filter (lowTag D)).length) (s := (rest.filter (lowTag D)).sum)
      (k := k) hk (by omega) ltN
    simpa [profileOf, List.count_append,List.count_replicate,List.filter_append,
      hne, hnm, hdn', hkl, hLowTop, Nat.add_comm,Nat.add_left_comm,Nat.add_assoc,
      Nat.add_sub_cancel_left] using ht

#print axioms profile_bridge


theorem profile_first {D : Nat} (hD : 3 ≤ D) {pre : List Nat}
    (h : ListInv D (List.replicate D (D-1)) pre) :
    ∃ d, 0 < d ∧ d ≤ D ∧
      profileOf D pre = (if d = D then ⟨D+1,0,0,0⟩ else
        if d+1 = D then ⟨d,D-d+1,0,0⟩ else ⟨d,D-d,1,d⟩) ∧ D ∈ pre := by
  obtain ⟨inc,rest,hk,hpost,hpre,hmax,hsmallI,hsmallR,hprior⟩ := h
  let k := inc.length
  have hkn : inc.length + rest.length = D := by
    simpa using hpost.length_eq.symm
  have hrestlen : rest.length = D-k := by change k + rest.length = D at hkn; omega
  have hI : ∀ x ∈ inc, x = D-1 := by
    intro x hxi
    have hh := hpost.mem_iff.mpr (List.mem_append_left rest hxi)
    exact (List.mem_replicate.mp hh).2
  have hR : ∀ x ∈ rest, x = D-1 := by
    intro x hxi
    have hh := hpost.mem_iff.mpr (List.mem_append_right inc hxi)
    exact (List.mem_replicate.mp hh).2
  have hr : inc = List.replicate k (D-1) := List.eq_replicate_of_mem hI
  have hrR : rest = List.replicate (D-k) (D-1) := List.eq_replicate_iff.mpr ⟨hrestlen,hR⟩
  have hp : pre.Perm (k :: List.replicate k D ++ List.replicate (D-k) (D-1)) := by
    refine hpre.trans ?_
    change (k :: inc.map Nat.succ ++ rest).Perm _
    rw [hr,hrR,List.map_replicate]
    change (k :: List.replicate k (D-1+1) ++ _).Perm _
    rw [show D-1+1 = D by omega]
  refine ⟨k,hk,by change k + rest.length = D at hkn; omega,?_,?_⟩
  · rw [profileOf_perm hp]
    have hdn : D-1 ≠ D := by omega
    have hdn' : D ≠ D-1 := Ne.symm hdn
    have ht : lowTag D D = false := by unfold lowTag; simp
    have hn : lowTag D (D-1) = false := by unfold lowTag; simp; omega
    by_cases e : k = D
    · rw [e]
      simp [profileOf,List.count_replicate,
        hdn',ht]
    · by_cases e' : k+1 = D
      · have heq : k = D-1 := by omega
        rw [ite_eq_right e, ite_eq_left e']
        simp [profileOf,List.count_append,List.count_replicate,List.filter_append,heq,
          hdn,hdn',ht,hn,Nat.add_comm]
      · have hlt : k+1 < D := by change k + rest.length = D at hkn; omega
        have hlow : lowTag D k = true := by unfold lowTag; simp; exact ⟨hk,hlt⟩
        have hneq : k ≠ D-1 := by omega
        simp [profileOf,List.count_append,List.count_replicate,List.filter_append,
          e,e',hneq,hdn,hdn',ht,hn,hlow]
  · exact hp.mem_iff.mpr (List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_replicate.mpr ⟨Nat.ne_of_gt hk,rfl⟩)))

theorem max_persists {D : Nat} {a b : List Nat} (hm : D ∈ a) (h : ListInv D a b) :
    D ∈ b := by
  obtain ⟨inc,rest,_,ha,hb,hmax,_,_,_⟩ := h
  rcases List.mem_append.mp (ha.mem_iff.mp hm) with hi | hr
  · have bad : D+1 ∈ b := hb.mem_iff.mpr (List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_map.mpr ⟨D,hi,rfl⟩)))
    have := hmax _ bad
    omega
  · exact hb.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_append_right _ hr))

inductive ListReach (D : Nat) (p : List Nat) : List Nat → Prop where
  | refl : ListReach D p p
  | step {q r} : ListReach D p q → ListInv D q r → ListReach D p r

theorem profile_trace {D : Nat} (hD : 3 ≤ D) {a b : List Nat} (hm : D ∈ a)
    (h : ListReach D a b) :
    Reach D (profileOf D a) (profileOf D b) ∧ D ∈ b := by
  induction h with
  | refl => exact ⟨.refl,hm⟩
  | step _ hr ih =>
    exact ⟨.step ih.1 (profile_bridge hD ih.2 hr),max_persists ih.2 hr⟩

#print axioms profile_first
#print axioms profile_trace


theorem ListReach.prepend {D : Nat} {a b c : List Nat}
    (hab : ListInv D a b) (hbc : ListReach D b c) : ListReach D a c := by
  induction hbc with
  | refl => exact .step .refl hab
  | step _ hs ih => exact .step ih hs

theorem ListReach.first {D : Nat} {a b : List Nat} (h : ListReach D a b) :
    a = b ∨ ∃ c, ListInv D a c ∧ ListReach D c b := by
  induction h with
  | refl => exact Or.inl rfl
  | step _ hs ih =>
    rcases ih with rfl | ⟨c,hc,hd⟩
    · exact Or.inr ⟨_,hs,.refl⟩
    · exact Or.inr ⟨c,hc,.step hd hs⟩

def Classification (D : Nat) (p : Profile) : Prop :=
    (p.top = D+1 ∧ p.next = 0 ∧ p.count = 0 ∧ p.total = 0) ∨
    (p.top + p.next = D ∧ p.total = p.top) ∨
    (p.top + p.next = D+1 ∧ p.next + p.total = 2 ∧ p.count ≤ p.total) ∨
    (D = 3 ∧ (p = ⟨4,1,0,0⟩ ∨ p = ⟨5,0,1,1⟩))

theorem classify_list_trace {D : Nat} (hD : 3 ≤ D) {l : List Nat}
    (h : ListReach D (List.replicate D (D-1)) l) :
    Classification D (profileOf D l) := by
  rcases h.first with he | ⟨q,hstep,hq⟩
  · rw [← he]
    have ht : D - 1 ≠ D := by omega
    have hn : lowTag D (D-1) = false := by unfold lowTag; simp; omega
    exact Or.inr (Or.inl (by simp [profileOf,ht,hn,List.count_replicate]))
  · obtain ⟨d,hd,hdD,hp,hm⟩ := profile_first hD hstep
    have hr := (profile_trace hD hm hq).1
    rw [hp] at hr
    by_cases h4 : 4 ≤ D
    · rcases after_first h4 hd hdD hr with h1 | h2 | h3
      · exact Or.inl (by rw [h1]; simp)
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
    · have hh : D = 3 := by omega
      subst D
      have hd' : d = 1 ∨ d = 2 ∨ d = 3 := by omega
      rcases hd' with rfl | rfl | rfl
      · change Reach 3 ⟨1,2,1,1⟩ _ at hr
        have hc := positive_low_closed (by decide) (by decide) hr
        rcases hc with ⟨h1,h2,_,_,_,_⟩
        change 1+2 = (profileOf 3 l).top+(profileOf 3 l).next at h1
        change 1+2 = (profileOf 3 l).total+(profileOf 3 l).next at h2
        exact Or.inr (Or.inl ⟨by omega,by omega⟩)
      · change Reach 3 ⟨2,2,0,0⟩ _ at hr
        rcases three_after_next hr with hcone | he | he
        · rcases hcone with ⟨h1,h2,_,_,h5,_⟩
          change 2+2 = (profileOf 3 l).top+(profileOf 3 l).next at h1
          change 0+2 = (profileOf 3 l).total+(profileOf 3 l).next at h2
          exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega,h5⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨rfl,Or.inl he⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨rfl,Or.inr he⟩))
      · change Reach 3 ⟨4,0,0,0⟩ _ at hr
        have ht := no_next_entries (by decide) hr
        exact Or.inl (by rw [ht]; decide)

#print axioms classify_list_trace


/-- A forward minimum-layoff step in the complement. -/
def ListFwd (D : Nat) (pre post : List Nat) : Prop :=
  ∃ d : Nat, ∃ targets rest : List Nat, targets.length = d ∧
    pre.Perm (d :: targets ++ rest) ∧ post.Perm (targets.map (· - 1) ++ rest) ∧
    (∀ a ∈ pre, a ≤ D) ∧
    (∀ a ∈ targets, d ≤ a) ∧
    (∀ b ∈ rest, d ≤ b) ∧
    (∀ a ∈ targets, ∀ b ∈ rest, b ≤ a)

inductive FwdTo (D : Nat) (last : List Nat) : List Nat → Prop where
  | refl : FwdTo D last last
  | step {pre post} : ListFwd D pre post → FwdTo D last post → FwdTo D last pre

def positive (l : List Nat) : List Nat := l.filter (fun a => decide (0 < a))
def tall (t : Nat) (l : List Nat) : Nat := (l.filter (fun a => decide (t ≤ a))).length

theorem tall_map_pred (t : Nat) (l : List Nat) :
    tall t (l.map (· - 1)) ≤ tall t l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    by_cases h : t ≤ a - 1
    · have h' : t ≤ a := by omega
      simpa [tall,h,h'] using Nat.succ_le_succ ih
    · by_cases h' : t ≤ a
      · simp [tall,h,h'] at *
        omega
      · simpa [tall,h,h'] using ih

theorem tall_perm {t : Nat} {xs ys : List Nat} (h : xs.Perm ys) :
    tall t xs = tall t ys := (h.filter _).length_eq

theorem fwd_tall {D t : Nat} {pre post : List Nat} (h : ListFwd D pre post) :
    tall t post ≤ tall t pre := by
  obtain ⟨d,a,b,_,hp,hq,_,_,_,_⟩ := h
  rw [tall_perm hp,tall_perm hq]
  have hle := tall_map_pred t a
  by_cases hh : t ≤ d <;> simp [tall,List.filter_append,hh] at * <;> omega

theorem tall_preserved {D t : Nat} {pre last : List Nat} (h : FwdTo D last pre) :
    tall t last ≤ tall t pre := by
  induction h with
  | refl => exact Nat.le_refl _
  | step hs _ ih => exact Nat.le_trans ih (fwd_tall hs)

theorem all_targets_tall {D r : Nat} (hrD : D ≤ r) (hr : 3 ≤ r)
    {pre post : List Nat} (hf : ListFwd D pre post)
    (hTall : r ≤ tall (r-1) pre) :
    (positive pre).Perm (positive post) ∨
      ListInv D (positive post) (positive pre) := by
  obtain ⟨d,a,b,hlen,hpre,hpost,hmax,hminA,hminB,hprio⟩ := hf
  by_cases hd : d = 0
  · left
    have he : a = [] := List.length_eq_zero_iff.mp (hlen.trans hd)
    subst a
    subst d
    simp at hpre hpost
    exact ((hpre.filter _).trans (by simp)).trans (hpost.filter _).symm
  have hD : d ≤ D := hmax _ (hpre.mem_iff.mpr (List.mem_cons_self ..))
  have hta : ∀ x ∈ a, r-1 ≤ x := by
    intro x hx
    by_cases no : r-1 ≤ x
    · exact no
    exfalso
    have hb : ∀ y ∈ b, decide (r-1 ≤ y) = false := by
      intro y hy
      have q := hprio x hx y hy
      simp
      omega
    have hfb : b.filter (fun y => decide (r-1 ≤ y)) = [] :=
      List.filter_eq_nil_iff.mpr (fun y hy => by rw [hb y hy]; decide)
    have hfd : ¬ r-1 ≤ d := by have hh := hminA x hx; omega
    have hfa : (a.filter (fun y => decide (r-1 ≤ y))).length < a.length := by
      apply List.length_filter_lt_length_iff_exists.mpr
      exact ⟨x,hx,by simp; omega⟩
    rw [tall_perm hpre] at hTall
    simp only [tall, List.filter_cons, decide_eq_false hfd, Bool.false_eq_true, ite_false, List.filter_append, hfb, List.append_nil] at hTall
    omega
  have hpa : a.filter (fun y => decide (0 < y)) = a := by
    apply List.filter_eq_self.mpr
    intro x hx
    have h := hta x hx
    simp
    omega
  have hpb : b.filter (fun y => decide (0 < y)) = b := by
    apply List.filter_eq_self.mpr
    intro x hx
    have h := hminB x hx
    simp
    omega
  have hpa' : (a.map (· - 1)).filter (fun y => decide (0 < y)) = a.map (· - 1) := by
    apply List.filter_eq_self.mpr
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have h := hta _ hy
    simp
    omega
  have hz : a = (a.map (· - 1)).map Nat.succ := by
    rw [List.map_map]
    calc
      a = a.map id := (List.map_id a).symm
      _ = a.map (Nat.succ ∘ (· - 1)) := by
        apply List.map_congr_left
        intro x hx
        have h := hta x hx
        simp
        omega
  right
  refine ⟨a.map (·-1),b,by simp; omega,?_,?_,?_,?_,?_,?_⟩
  · have h := hpost.filter (fun y => decide (0 < y))
    simpa [positive,List.filter_append,hpa',hpb] using h
  · have h := hpre.filter (fun y => decide (0 < y))
    have hdp : 0 < d := by omega
    simp [List.filter_append,hdp,hpa,hpb] at h
    simpa [positive,← hz,hlen] using h
  · intro x hx
    exact hmax x ((List.mem_filter.mp hx).1)
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have hy' := hminA y hy
    have hty := hta y hy
    simp
    omega
  · intro x hx
    have hy := hminB x hx
    simp
    omega
  · intro x hx y hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    have hh := hprio _ hz _ hy
    omega


theorem reverse_forward_trace {D r : Nat} (hrD : D ≤ r) (hr : 3 ≤ r)
    {l : List Nat} (h : FwdTo D (List.replicate r (r-1)) l) :
    ∃ q, q.Perm (positive l) ∧ ListReach D (List.replicate r (r-1)) q := by
  have ht : r ≤ tall (r-1) l := by
    have h1 := tall_preserved (t := r-1) h
    simpa [tall,List.filter_replicate, show r ≤ r-1+1 by omega] using h1
  induction h with
  | refl =>
    have hh : 0 < r-1 := by omega
    exact ⟨_,by simp [positive,hh],.refl⟩
  | @step pre post hf hrest ih =>
    have ht' : r ≤ tall (r-1) post := by
      have h1 := tall_preserved (t := r-1) hrest
      simpa [tall,List.filter_replicate, show r ≤ r-1+1 by omega] using h1
    obtain ⟨q,hq,htre⟩ := ih ht'
    rcases all_targets_tall hrD hr hf ht with hs | hs
    · exact ⟨q,hq.trans hs.symm,htre⟩
    · obtain ⟨a,b,ha,hb,hc,hd,he,hf,hg⟩ := hs
      exact ⟨_,List.Perm.refl _,.step htre ⟨a,b,ha,hq.trans hb,hc,hd,he,hf,hg⟩⟩

theorem last_degree_bound {D r : Nat} (hr : 0 < r) {l : List Nat}
    (hmax : ∀ x ∈ l, x ≤ D) (h : FwdTo D (List.replicate r (r-1)) l) :
    r ≤ D+1 := by
  induction h with
  | refl =>
    have he := hmax (r-1) (List.mem_replicate.mpr ⟨Nat.ne_of_gt hr,rfl⟩)
    omega
  | step hs _ ih =>
    apply ih
    obtain ⟨d,a,b,_,hp,hq,_,_,_,_⟩ := hs
    intro x hx
    rcases List.mem_append.mp (hq.mem_iff.mp hx) with hx | hx
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact Nat.le_trans (Nat.sub_le _ _) (hmax y (hp.mem_iff.mpr
        (List.mem_cons_of_mem _ (List.mem_append_left _ hy))))
    · exact hmax x (hp.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_append_right _ hx)))

theorem no_step_from_max {D : Nat} {l : List Nat}
    (h : ListInv D (List.replicate (D+1) D) l) : False := by
  obtain ⟨a,b,ha,hp,hq,hm,_,_,_⟩ := h
  obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp ha
  have he : x = D := (List.mem_replicate.mp
    (hp.mem_iff.mpr (List.mem_append_left _ hx))).2
  subst x
  have hd : Nat.succ D ∈ l := hq.mem_iff.mpr (List.mem_cons_of_mem _
    (List.mem_append_left _ (List.mem_map.mpr ⟨D,hx,rfl⟩)))
  have := hm _ hd
  omega

theorem forward_classification {D r : Nat} (hD : 3 ≤ D) (hrD : D ≤ r)
    {l : List Nat} (hm : ∀ x ∈ l, x ≤ D)
    (h : FwdTo D (List.replicate r (r-1)) l) :
    (positive l).Perm (List.replicate (D+1) D) ∨
    Classification D (profileOf D (positive l)) := by
  have hr : 3 ≤ r := by omega
  have hupper := last_degree_bound (by omega) hm h
  obtain ⟨q,hq,ht⟩ := reverse_forward_trace hrD hr h
  have hh : r = D ∨ r = D+1 := by omega
  rcases hh with rfl | rfl
  · exact Or.inr ((profileOf_perm hq).symm ▸ classify_list_trace hD ht)
  · have hre : D + 1 - 1 = D := by omega
    rw [hre] at ht
    rcases ht.first with he | ⟨_,hs,_⟩
    · simpa [← he] using (Or.inl hq.symm :
          (positive l).Perm q ∨ Classification D (profileOf D (positive l)))
    · exact False.elim (no_step_from_max hs)

#print axioms forward_classification

end ReverseResidue







