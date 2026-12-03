import PortProof
namespace F614040
open EG19980

abbrev raw (a : A) : LiftVertex := (a.1.val,a.2.val)
def bounded (p : LiftVertex) := p.1 < 936 ∧ p.2 < 15
def mkA (p : LiftVertex) (h : bounded p) : A := (⟨p.1,h.1⟩,⟨p.2,h.2⟩)
theorem rawInjective {a b : A} (h : raw a = raw b) : a = b :=
  Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

theorem portFacts (u w : Nat) (hu : u<936) (hw : w ∈ ports) :
    PortNbr u w ∈ nbr u ∧ portAt u (PortNbr u w) = w := by
  have h := (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (allPort u hu)).1) w hw
  exact ⟨List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp h).1,
        beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2⟩

theorem portLess {w : Nat} (h : w ∈ ports) : w<15 := by
  simp [ports] at h
  omega

theorem liftIsBounded (a : A) (p : LiftVertex) (hp : p ∈ liftNbr (raw a)) : bounded p := by
  simp only [liftNbr] at hp
  split at hp
  · rename_i check
    rcases List.mem_cons.mp hp with rfl | h
    · have pn := portFacts a.1.val a.2.val a.1.isLt (List.contains_iff_mem.mp check)
      have base := (degreeFacts a.1.isLt).2.2 _ pn.1
      exact ⟨base.1,portLess (portNeighbor (a:=⟨_,base.1⟩) (b:=a.1) base.2.2).1⟩
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
      exact ⟨a.1.isLt,((hGadget _ a.2.isLt).2 _ hz).1⟩
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
    exact ⟨a.1.isLt,((hGadget _ a.2.isLt).2 _ hz).1⟩

theorem liftRepresents (a b : A) : raw b ∈ liftNbr (raw a) ↔ R a b := by
  constructor
  · intro h
    simp only [liftNbr] at h
    split at h
    · rename_i check
      rcases List.mem_cons.mp h with ext | intr
      · have p := portFacts a.1.val a.2.val a.1.isLt (List.contains_iff_mem.mp check)
        have hx : b.1.val = PortNbr a.1.val a.2.val := congrArg Prod.fst ext
        have hy : b.2.val = portAt (PortNbr a.1.val a.2.val) a.1.val := congrArg Prod.snd ext
        refine Or.inr ⟨?_, ?_, ?_⟩
        · change b.1.val ∈ nbr a.1.val
          rw [hx]; exact p.1
        · rw [hx]
          exact p.2.symm
        · rwa [hx]
      · obtain ⟨z,hz,hz'⟩ := List.mem_map.mp intr
        have he : z = b.2.val := congrArg Prod.snd hz'
        exact Or.inl ⟨Fin.ext (congrArg Prod.fst hz'), by simpa [←he] using hz⟩
    · obtain ⟨z,hz,hz'⟩ := List.mem_map.mp h
      have he : z = b.2.val := congrArg Prod.snd hz'
      exact Or.inl ⟨Fin.ext (congrArg Prod.fst hz'), by simpa [←he] using hz⟩
  · intro h
    simp only [liftNbr]
    rcases h with ⟨eq,hin⟩ | ⟨e,atA,atB⟩
    · have hmap : (b.1.val,b.2.val) ∈ List.map (fun z => (a.1.val,z)) (Hn a.2.val) :=
        List.mem_map.mpr ⟨b.2.val,hin,by rw [eq]⟩
      split
      · exact List.mem_cons_of_mem _ hmap
      · exact hmap
    · have pn := portNeighbor e
      have prt : ports.contains a.2.val = true := List.contains_iff_mem.mpr (atA.symm ▸ pn.1)
      rw [if_pos prt]
      apply List.mem_cons.mpr
      left
      have hz : PortNbr a.1.val a.2.val = b.1.val := by rw [atA]; exact pn.2
      exact Prod.ext hz.symm (by simpa only [hz] using atB)

theorem gadgetNodup (w : Nat) (hw : w < 15) : (Hn w).Nodup := by
  have hh : (List.range 15).all (fun w => decide (Hn w).Nodup) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp hh) w (List.mem_range.mpr hw))

theorem liftCard (a : A) : (liftNbr (raw a)).length = 3 ∧ (liftNbr (raw a)).Nodup := by
  have len := (hGadget _ a.2.isLt).1
  have insideND : (List.map (fun z => (a.1.val,z)) (Hn a.2.val)).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact (gadgetNodup _ a.2.isLt).imp (fun ne h => ne (congrArg Prod.snd h))
  simp only [liftNbr]
  split
  · rename_i h
    have p := portFacts a.1.val a.2.val a.1.isLt (List.contains_iff_mem.mp h)
    have sep := ((degreeFacts a.1.isLt).2.2 _ p.1).2.1
    refine ⟨by simp [len,ds,List.contains_iff_mem.mp h], List.nodup_cons.mpr ⟨?_,insideND⟩⟩
    intro eq
    obtain ⟨z,_,he⟩ := List.mem_map.mp eq
    exact sep (congrArg Prod.fst he).symm
  · rename_i h
    have eq : a.2.val ∉ ports := fun hp => h (List.contains_iff_mem.mpr hp)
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
end F614040
