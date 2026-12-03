import ReverseResidue

namespace StandardTrace

open ReverseResidue

/-- One positive Havel--Hakimi step: remove a largest entry and decrement
the largest d entries of the tail. Positive adjusted entries are required
because this is a legal degree-sequence trace. -/
def HHStep (xs ys : List Nat) : Prop :=
  ∃ d : Nat, ∃ chosen rest : List Nat, 0 < d ∧ chosen.length = d ∧
    xs.Perm (d :: chosen ++ rest) ∧
    ys.Perm (chosen.map (· - 1) ++ rest) ∧
    (∀ x ∈ xs, x ≤ d) ∧
    (∀ x ∈ chosen, 0 < x) ∧
    (∀ a ∈ chosen, ∀ b ∈ rest, b ≤ a)

/-- The Havel--Hakimi residue is the length of the terminal zero list. -/
inductive HHTo (r : Nat) : List Nat → Prop where
  | done : HHTo r (List.replicate r 0)
  | step {xs ys} : HHStep xs ys → HHTo r ys → HHTo r xs

def complementDegrees (xs : List Nat) : List Nat :=
  xs.map (fun x => xs.length - 1 - x)

theorem comp_step {D : Nat} {xs ys : List Nat} (h : HHStep xs ys)
    (hD : ∀ x ∈ complementDegrees xs, x ≤ D) :
    ListFwd D (complementDegrees xs) (complementDegrees ys) := by
  obtain ⟨d,a,b,hd,ha,hs,ht,hmax,hposa,hord⟩ := h
  have hxs : xs.length = a.length + b.length + 1 := by simpa using hs.length_eq
  have hys : ys.length = a.length + b.length := by simpa using ht.length_eq
  let s := a.length + b.length
  let A := a.map (fun x => s-x)
  let B := b.map (fun x => s-x)
  have hAmap : (a.map (·-1)).map (fun x => s-1-x) = A := by
    unfold A
    rw [List.map_map]
    apply List.map_congr_left
    intro x hx
    have h := hposa x hx
    dsimp
    omega
  have hBmap : b.map (fun x => s-1-x) = B.map (·-1) := by
    unfold B
    rw [List.map_map]
    apply List.map_congr_left
    intro x hx
    dsimp
    omega
  have hDel : s-d = b.length := by dsimp [s]; omega
  have hPre : (complementDegrees xs).Perm (b.length :: A ++ B) := by
    unfold complementDegrees
    have hp := hs.map (fun x => xs.length - 1 - x)
    rw [show xs.length-1 = s by omega] at hp
    simpa [A,B,hDel,List.map_append, show xs.length-1 = s by omega] using hp
  have hPost : (complementDegrees ys).Perm (A ++ B.map (·-1)) := by
    unfold complementDegrees
    have hp := ht.map (fun x => ys.length - 1 - x)
    rw [hys,List.map_append] at hp
    change (ys.map (fun x => s-1-x)).Perm
      ((a.map (·-1)).map (fun x => s-1-x) ++ b.map (fun x => s-1-x)) at hp
    rw [hAmap,hBmap] at hp
    simpa [show ys.length = s by omega] using hp
  refine ⟨b.length,B,A,by simp [B],?_,?_,hD,?_,?_,?_⟩
  · exact hPre.trans (List.Perm.cons _ List.perm_append_comm)
  · exact hPost.trans List.perm_append_comm
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have hh := hmax y (hs.mem_iff.mpr (List.mem_cons_of_mem _
      (List.mem_append_right _ hy)))
    exact hDel ▸ (Nat.sub_le_sub_left hh s)
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have hh := hmax y (hs.mem_iff.mpr (List.mem_cons_of_mem _
      (List.mem_append_left _ hy)))
    exact hDel ▸ (Nat.sub_le_sub_left hh s)
  · intro x hx y hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hy
    exact Nat.sub_le_sub_left (hord w hw z hz) s

theorem fwd_preserves_max {D : Nat} {xs ys : List Nat} (h : ListFwd D xs ys) :
    ∀ x ∈ ys, x ≤ D := by
  obtain ⟨d,a,b,_,hp,hq,hm,_,_,_⟩ := h
  intro x hx
  rcases List.mem_append.mp (hq.mem_iff.mp hx) with h | h
  · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    exact Nat.le_trans (Nat.sub_le _ _) (hm y (hp.mem_iff.mpr
      (List.mem_cons_of_mem _ (List.mem_append_left _ hy))))
  · exact hm x (hp.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_append_right _ h)))

theorem fwd_replace_start {D : Nat} {last xs ys : List Nat}
    (h : FwdTo D last xs) (hp : ys.Perm xs) :
    ys.Perm last ∨ FwdTo D last ys := by
  cases h with
  | refl => exact Or.inl hp
  | step hs ht =>
    right
    apply FwdTo.step _ ht
    obtain ⟨d,a,b,hl,h1,h2,hm,h3,h4,h5⟩ := hs
    exact ⟨d,a,b,hl,hp.trans h1,h2,fun x hx => hm x (hp.mem_iff.mp hx),h3,h4,h5⟩

theorem comp_trace {D r : Nat} {xs : List Nat} (h : HHTo r xs)
    (hD : ∀ x ∈ complementDegrees xs, x ≤ D) :
    FwdTo D (List.replicate r (r-1)) (complementDegrees xs) := by
  induction h with
  | done =>
    have he : complementDegrees (List.replicate r 0) = List.replicate r (r-1) := by
      simp [complementDegrees]
    rw [he]
    exact .refl
  | step hs _ ih =>
    have hf := comp_step hs hD
    exact .step hf (ih (fwd_preserves_max hf))

#print axioms comp_trace
end StandardTrace

