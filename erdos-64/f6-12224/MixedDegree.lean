import MixedGraph
import Degree
import ConcreteNoCycles
namespace F614040.Mixed
open EG19980 EG64

abbrev raw (a : A) : LiftVertex := ((f a).val,(slot a).val)
def bounded (p : LiftVertex) := p.1 < 936 ∧ p.2 < 15 ∧ permitted (short p.1) p.2 = true
def mkA (p : LiftVertex) (h : bounded p) : A := ⟨(⟨p.1,h.1⟩,⟨p.2,h.2.1⟩),h.2.2⟩
theorem rawInjective {a b : A} (h : raw a = raw b) : a = b :=
  vertExt (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

def liftNbr (x : LiftVertex) : List LiftVertex :=
  let u := x.1
  let w := x.2
  let inner := (inside (short u) w).map (fun z => (u,z))
  if ports.contains w then
    let v := PortNbr u w
    (v,portAt v u)::inner
  else inner

theorem liftIsBounded (a : A) (p : LiftVertex) (hp : p ∈ liftNbr (raw a)) : bounded p := by
  simp only [liftNbr] at hp
  split at hp
  · rename_i check
    rcases List.mem_cons.mp hp with rfl | h
    · have pn := portFacts (f a).val (slot a).val (f a).isLt (List.contains_iff_mem.mp check)
      have base := (degreeFacts (f a).isLt).2.2 _ pn.1
      have ph := (portNeighbor (a:=⟨_,base.1⟩) (b:=(f a)) base.2.2).1
      exact ⟨base.1,portLess ph,ports_allowed _ ph⟩
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
      exact ⟨(f a).isLt,((localShape _ (slot a).isLt a.property).2 _ hz).1.1,
        ((localShape _ (slot a).isLt a.property).2 _ hz).2.1⟩
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
    exact ⟨(f a).isLt,((localShape _ (slot a).isLt a.property).2 _ hz).1.1,
        ((localShape _ (slot a).isLt a.property).2 _ hz).2.1⟩

theorem liftRepresents (a b : A) : raw b ∈ liftNbr (raw a) ↔ R a b := by
  constructor
  · intro h
    simp only [liftNbr] at h
    split at h
    · rename_i check
      rcases List.mem_cons.mp h with ext | intr
      · have p := portFacts (f a).val (slot a).val (f a).isLt (List.contains_iff_mem.mp check)
        have hx : (f b).val = PortNbr (f a).val (slot a).val := congrArg Prod.fst ext
        have hy : (slot b).val = portAt (PortNbr (f a).val (slot a).val) (f a).val := congrArg Prod.snd ext
        refine Or.inr ⟨?_, ?_, ?_⟩
        · change (f b).val ∈ nbr (f a).val
          rw [hx]; exact p.1
        · rw [hx]
          exact p.2.symm
        · rwa [hx]
      · obtain ⟨z,hz,hz'⟩ := List.mem_map.mp intr
        have he : z = (slot b).val := congrArg Prod.snd hz'
        exact Or.inl ⟨Fin.ext (congrArg Prod.fst hz'), by simpa [←he] using hz⟩
    · obtain ⟨z,hz,hz'⟩ := List.mem_map.mp h
      have he : z = (slot b).val := congrArg Prod.snd hz'
      exact Or.inl ⟨Fin.ext (congrArg Prod.fst hz'), by simpa [←he] using hz⟩
  · intro h
    simp only [liftNbr]
    rcases h with ⟨eq,hin⟩ | ⟨e,atA,atB⟩
    · have hmap : ((f b).val,(slot b).val) ∈ List.map (fun z => ((f a).val,z)) (inside (short (f a).val) (slot a).val) :=
        List.mem_map.mpr ⟨(slot b).val,hin,by rw [eq]⟩
      split
      · exact List.mem_cons_of_mem _ hmap
      · exact hmap
    · have pn := portNeighbor e
      have prt : ports.contains (slot a).val = true := List.contains_iff_mem.mpr (atA.symm ▸ pn.1)
      rw [if_pos prt]
      apply List.mem_cons.mpr
      left
      have hz : PortNbr (f a).val (slot a).val = (f b).val := by rw [atA]; exact pn.2
      exact Prod.ext hz.symm (by simpa only [hz] using atB)

theorem liftCard (a : A) : (liftNbr (raw a)).length = 3 ∧ (liftNbr (raw a)).Nodup := by
  have len := (localShape _ (slot a).isLt a.property).1.1
  have insideND : (List.map (fun z => ((f a).val,z)) (inside (short (f a).val) (slot a).val)).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact ((localShape _ (slot a).isLt a.property).1.2).imp (fun ne h => ne (congrArg Prod.snd h))
  simp only [liftNbr]
  split
  · rename_i h
    have p := portFacts (f a).val (slot a).val (f a).isLt (List.contains_iff_mem.mp h)
    have sep := ((degreeFacts (f a).isLt).2.2 _ p.1).2.1
    refine ⟨by simp [len,ds,List.contains_iff_mem.mp h], List.nodup_cons.mpr ⟨?_,insideND⟩⟩
    intro eq
    obtain ⟨z,_,he⟩ := List.mem_map.mp eq
    exact sep (congrArg Prod.fst he).symm
  · rename_i h
    have eq : (slot a).val ∉ ports := fun hp => h (List.contains_iff_mem.mpr hp)
    exact ⟨by simp [len,ds,eq],insideND⟩

theorem rawListThree (a : A) : ∃ x y z, liftNbr (raw a) = [x,y,z] := by
  have hl := (liftCard a).1
  generalize hh : liftNbr (raw a) = l at hl ⊢
  rcases l with _ | ⟨x,_|⟨y,_|⟨z,_|⟨w,ws⟩⟩⟩⟩ <;> simp at hl ⊢

theorem preciselyThree (a : A) : ∃ x y z : A, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    ∀ b, R a b ↔ b = x ∨ b = y ∨ b = z := by
  obtain ⟨p,q,r,e⟩ := rawListThree a
  let x := mkA p (liftIsBounded a p (by simp [e]))
  let y := mkA q (liftIsBounded a q (by simp [e]))
  let z := mkA r (liftIsBounded a r (by simp [e]))
  have hv := (liftCard a).2
  rw [e] at hv
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,not_false_eq_true,List.nodup_nil,and_self,and_true] at hv
  refine ⟨x,y,z,fun h => hv.1.1 (congrArg raw h),fun h => hv.1.2 (congrArg raw h),
    fun h => hv.2 (congrArg raw h),?_⟩
  intro b
  rw [←liftRepresents,e]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  have one (p : LiftVertex) (h : bounded p) : raw b = p ↔ b = mkA p h := by
    constructor
    · intro eq
      exact rawInjective (a:=b) (b:=mkA p h) eq
    · intro eq
      exact congrArg raw eq
  exact or_congr (one p _) (or_congr (one q _) (one r _))
theorem contained_noBadLength {n : Nat} (c : ClosedSeq A R n)
    (hn : BadLength n)
    (hs : ∀ i, i < n → f (c.x i) = f (c.x (i+1))) : False := by
  have hc := c.constant_base_of_no_cross f hs
  let w : Nat → Nat := fun i => (slot (c.x i)).val
  have winj (i j : Nat) (hi : i < n) (hj : j < n) (he : w i = w j) : i = j :=
    c.injective i j hi hj (vertExt ((hc i (by omega)).trans (hc j (by omega)).symm)
      (Fin.eq_of_val_eq he))
  have length : n ≤ 15 := by
    let l := List.ofFn (fun i : Fin n => w i.val)
    have len : l.length = n := by simp [l]
    have nd : l.Nodup := by
      rw [List.nodup_iff_pairwise_ne,List.pairwise_iff_getElem]
      intro i j hi hj hij heq
      have hi' : i < n := by omega
      have hj' : j < n := by omega
      change (List.ofFn (fun i : Fin n => w i.val))[i] =
        (List.ofFn (fun i : Fin n => w i.val))[j] at heq
      simp only [List.getElem_ofFn] at heq
      have eq := winj i j hi' hj' heq
      omega
    have ss : l ⊆ List.range 15 := by
      intro i h
      change i ∈ List.ofFn (fun j : Fin n => w j.val) at h
      obtain ⟨z,hz⟩ := List.mem_ofFn.mp h
      rw [← hz]
      exact List.mem_range.mpr (slot (c.x z.val)).isLt
    have cap := nd.length_le_of_subset ss
    rw [len,List.length_range] at cap
    exact cap
  apply noBadLocalCycle (short (f (c.x 0)).val) w n
  · unfold BadLength at hn
    omega
  · exact (slot (c.x 0)).isLt
  · intro i hi
    rw [← hc i (by omega)]
    exact insideEdge (c.adjacent _ hi) (hs _ hi)
  · exact winj
  · exact congrArg (fun a : A => (slot a).val) c.close

end F614040.Mixed
