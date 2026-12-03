import ReverseResidue
import GraphCombined

open scoped BigOperators
open Finset ReverseResidue Graffiti324Unbarred Graffiti324Count
namespace Graffiti324Bridge
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem filter_perm_toList {Q : Finset V} (p : V → Prop) [DecidablePred p] :
    (Q.toList.filter (fun x => decide (p x))).Perm (Q.filter p).toList := by
  apply List.perm_of_nodup_nodup_toFinset_eq
  · exact Q.nodup_toList.filter _
  · exact (Q.filter p).nodup_toList
  · ext x
    simp

noncomputable def degs (H : SimpleGraph V) (Q : Finset V) : List Nat :=
  Q.toList.map (fun v => (nbors H v).card)

theorem degs_filter {H : SimpleGraph V} {Q : Finset V} (p : Nat → Prop) [DecidablePred p] :
    ((degs H Q).filter (fun d => decide (p d))).Perm
    (degs H (Q.filter (fun x => p (nbors H x).card))) := by
  unfold degs
  rw [List.filter_map]
  exact (filter_perm_toList (fun v => p (nbors H v).card)).map _

theorem degs_sum (H : SimpleGraph V) (Q : Finset V) :
    (degs H Q).sum = ∑ u ∈ Q, (nbors H u).card := by
  unfold degs
  rw [← List.sum_toFinset _ Q.nodup_toList,Q.toList_toFinset]

theorem degs_length (H : SimpleGraph V) (Q : Finset V) : (degs H Q).length = Q.card := by
  simp [degs]

noncomputable def graphProfile (H : SimpleGraph V) (D : Nat) : Profile :=
  profileOf D (positive (degs H univ))

noncomputable def verticesOf (H : SimpleGraph V) (p : Nat → Prop) : Finset V := by
  classical exact univ.filter (fun v => p (nbors H v).card)

@[simp] theorem mem_verticesOf (H : SimpleGraph V) (p : Nat → Prop) (v : V) :
    v ∈ verticesOf H p ↔ p (nbors H v).card := by
  classical simp [verticesOf]

theorem profile_card_field (H : SimpleGraph V) {D : Nat} (hD : 3 ≤ D) {d : Nat}
    (hd : d = D ∨ d = D-1) :
    (positive (degs H univ)).count d = (verticesOf H (· = d)).card := by
  classical
  rw [List.count_eq_length_filter]
  have h : 0 < d := by rcases hd with rfl | rfl <;> omega
  unfold positive
  rw [List.filter_filter]
  have hf : (fun a : Nat => (a == d) && decide (0 < a)) =
      (fun a : Nat => decide (a = d)) := by
    funext x
    by_cases he : x = d <;> simp [he,h]
  rw [hf]
  rw [(degs_filter (H := H) (Q := univ) (· = d)).length_eq,degs_length]
  congr

theorem profile_low_fields (H : SimpleGraph V) (D : Nat) :
    let L := verticesOf H (fun d => 0 < d ∧ d+1 < D)
    (graphProfile H D).count = L.card ∧
      (graphProfile H D).total = ∑ u ∈ L, (nbors H u).card := by
  classical
  have hf : (fun a : Nat => lowTag D a && decide (0 < a)) = lowTag D := by
    funext a
    by_cases h : 0 < a <;> simp [lowTag,h]
  have hp := degs_filter (H := H) (Q := univ) (fun d => 0 < d ∧ d+1 < D)
  change (List.filter (lowTag D) (degs H univ)).Perm (degs H _) at hp
  dsimp [graphProfile,profileOf,positive]
  rw [List.filter_filter,hf,hp.length_eq,list_sum_perm hp,degs_length,degs_sum]
  simp [verticesOf]

theorem graph_profile_values (H : SimpleGraph V) {D : Nat} (hD : 3 ≤ D)
    (hmax : ∀ u, (nbors H u).card ≤ D) :
    let Q := verticesOf H (fun d => D-1 ≤ d)
    let p := graphProfile H D
    Q.card = p.top + p.next ∧
      (∑ u ∈ Q, (nbors H u).card) = p.top*D + p.next*(D-1) ∧
      (∑ u ∈ univ \ Q, (nbors H u).card) = p.total := by
  classical
  let A := verticesOf H (· = D)
  let B := verticesOf H (· = D-1)
  let Q := verticesOf H (fun d => D-1 ≤ d)
  let L := verticesOf H (fun d => 0 < d ∧ d+1 < D)
  let p := graphProfile H D
  change Q.card = p.top+p.next ∧ (∑ u ∈ Q, _) = _ ∧ (∑ u ∈ univ \ Q, _) = _
  have ht : p.top = A.card := profile_card_field H hD (Or.inl rfl)
  have hb : p.next = B.card := profile_card_field H hD (Or.inr rfl)
  have hl : p.total = ∑ u ∈ L, (nbors H u).card := (profile_low_fields H D).2
  have hQB : Q = A ∪ B := by
    ext x
    simp [Q,A,B]
    have hh := hmax x
    omega
  have hdis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x ha hb
    simp [A,B] at ha hb
    omega
  have hL : L = (univ \ Q).filter (fun x => 0 < (nbors H x).card) := by
    ext x
    simp [L,Q,Finset.mem_sdiff,and_comm]
  refine ⟨?_,?_,?_⟩
  · rw [hQB,Finset.card_union_of_disjoint hdis,ht,hb]
  · rw [hQB,Finset.sum_union hdis,ht,hb]
    congr 1
    · apply Finset.sum_const_nat
      intro x hx
      simpa [A] using hx
    · apply Finset.sum_const_nat
      intro x hx
      simpa [B] using hx
  · rw [hl,hL]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x hx hxn
    have hn : ¬ (0 < (nbors H x).card) := fun h => hxn (Finset.mem_filter.mpr ⟨hx,h⟩)
    omega

#print axioms graph_profile_values
end Graffiti324Bridge


namespace Graffiti324Bridge
open scoped BigOperators
open Finset ReverseResidue Graffiti324Unbarred Graffiti324Count
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem graph_profile_pos (H : SimpleGraph V) {D : Nat} (hD : 3 ≤ D)
    (hmax : ∀ u, (nbors H u).card ≤ D) :
    (verticesOf H (fun d => 0 < d)).card =
      (graphProfile H D).top + (graphProfile H D).next + (graphProfile H D).count := by
  classical
  let P := verticesOf H (fun d => 0 < d)
  let Q := verticesOf H (fun d => D-1 ≤ d)
  let L := verticesOf H (fun d => 0 < d ∧ d+1 < D)
  have he : P = Q ∪ L := by ext u; simp only [P,Q,L,Finset.mem_union,mem_verticesOf]; omega
  have hd : Disjoint Q L := by
    apply Finset.disjoint_left.mpr
    intro u hq hl
    simp [Q,L] at hq hl
    omega
  change P.card = _
  rw [he,Finset.card_union_of_disjoint hd,(graph_profile_values H hD hmax).1,
    (profile_low_fields H D).1]

theorem exception_excluded (H : SimpleGraph V)
    (hM : ∀ u v, H.Adj u v → (nbors H u ∪ nbors H v).card ≤ 4)
    (hmax : ∀ u, (nbors H u).card ≤ 3) :
    ¬ (graphProfile H 3 = ⟨4,1,0,0⟩ ∨ graphProfile H 3 = ⟨5,0,1,1⟩) := by
  classical
  intro he
  let T := verticesOf H (· = 3)
  let P := verticesOf H (fun d => 0 < d)
  have ht_eq : (graphProfile H 3).top = T.card := profile_card_field H (by decide) (Or.inl rfl)
  have hp_eq : P.card = _ := graph_profile_pos H (by decide) hmax
  have hT : 4 ≤ T.card := by rcases he with h | h <;> rw [h] at ht_eq <;> simp at ht_eq <;> omega
  have hP : P.card ≤ 6 := by rcases he with h | h <;> rw [h] at hp_eq <;> simp at hp_eq <;> omega
  have hPstrict : T.card < P.card := by
    rcases he with h | h <;> rw [h] at ht_eq hp_eq <;> simp at ht_eq hp_eq <;> omega
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  let B := insert z (nbors H z)
  have block_size (x : V) (hx : x ∈ T) :
      (insert x (nbors H x)).card = 4 := by
    have hn : x ∉ nbors H x := by simp [nbors_mem]
    have hd : (nbors H x).card = 3 := (mem_verticesOf H _ x).mp hx
    rw [Finset.card_insert_of_notMem hn,hd]
  have hB : B.card = 4 := block_size z hz
  have hclosed : ∀ u ∈ B, ∀ v, H.Adj u v → v ∈ B := by
    apply closed_nbors H z
    intro y hy
    have hd : (nbors H z).card = 3 := (mem_verticesOf H _ z).mp hz
    rw [hd]
    exact hM z y hy
  have block_subset (x : V) (hx : x ∈ T) : insert x (nbors H x) ⊆ P := by
    intro w hw
    apply (mem_verticesOf H _ w).mpr
    rcases Finset.mem_insert.mp hw with he | hw
    · subst w
      have hd : (nbors H x).card = 3 := (mem_verticesOf H _ x).mp hx
      omega
    · exact Finset.card_pos.mpr ⟨x,(nbors_mem H w x).mpr ((nbors_mem H x w).mp hw).symm⟩
  have hTP : T ⊆ B := by
    intro x hx
    by_contra hxB
    have hd : Disjoint B (insert x (nbors H x)) := by
      apply Finset.disjoint_left.mpr
      intro w hwB hw
      rcases Finset.mem_insert.mp hw with he | hw
      · subst w; exact hxB hwB
      · exact hxB (hclosed w hwB x ((nbors_mem H x w).mp hw).symm)
    have hs : B ∪ insert x (nbors H x) ⊆ P :=
      Finset.union_subset (block_subset z hz) (block_subset x hx)
    have hc := Finset.card_le_card hs
    rw [Finset.card_union_of_disjoint hd, hB, block_size x hx] at hc
    omega
  have hBT : B = T := (Finset.eq_of_subset_of_card_le hTP (by omega)).symm
  have hBP : B ⊆ P := block_subset z hz
  have hpb : (P \ B).card ≤ 1 := by
    rcases he with h | h
    · rw [h] at hp_eq
      simp at hp_eq
      rw [Finset.card_sdiff_of_subset hBP,hp_eq,hB]
    · rw [h] at ht_eq
      simp at ht_eq
      have hh := Finset.card_le_card hTP
      omega
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0 < (P \ B).card by
     rw [Finset.card_sdiff_of_subset hBP,hBT]; omega)
  have hwP := (Finset.mem_sdiff.mp hw).1
  have hwB := (Finset.mem_sdiff.mp hw).2
  obtain ⟨y,hy⟩ := Finset.card_pos.mp ((mem_verticesOf H _ w).mp hwP)
  have hy' := (nbors_mem H w y).mp hy
  have hyB : y ∉ B := fun h => hwB (hclosed y h w hy'.symm)
  have hyP : y ∈ P := (mem_verticesOf H _ y).mpr
    (Finset.card_pos.mpr ⟨w,(nbors_mem H y w).mpr hy'.symm⟩)
  have hsub : ({w,y} : Finset V) ⊆ P \ B := by
    intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with e | e
    · subst v; exact hw
    · subst v; exact Finset.mem_sdiff.mpr ⟨hyP,hyB⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_pair_eq_two_iff.mpr hy'.ne] at hc
  omega

#print axioms exception_excluded
end Graffiti324Bridge


namespace Graffiti324Bridge
open scoped BigOperators
open Finset ReverseResidue Graffiti324Unbarred Graffiti324Count
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem profile_to_blocks (H : SimpleGraph V) {D : Nat} (hD : 3 ≤ D)
    (hmax : ∀ u, (nbors H u).card ≤ D)
    (hM : ∀ u v, H.Adj u v → (nbors H u ∪ nbors H v).card ≤ D+1)
    (hP : Classification D (graphProfile H D)) :
    CenteredBlocks H := by
  classical
  let Q := verticesOf H (fun d => D-1 ≤ d)
  let p := graphProfile H D
  have ⟨hQ,hS,hL⟩ := graph_profile_values H hD hmax
  change Q.card = p.top+p.next at hQ
  change (∑ u ∈ Q, _) = p.top*D+p.next*(D-1) at hS
  change (∑ u ∈ univ \ Q, _) = p.total at hL
  change Classification D p at hP
  have eqDegree : D = (D-1)+1 := by omega
  have hm1 : p.top*D + p.next*(D-1) = (p.top+p.next)*(D-1)+p.top := by
    rw [Nat.add_mul]
    conv_lhs => rw [show p.top*D = p.top*(D-1)+p.top by
      conv_lhs => rw [eqDegree]
      rw [Nat.mul_succ]]
    omega
  have hm2 : p.top*D + p.next*(D-1)+p.next = (p.top+p.next)*D := by
    rw [Nat.add_mul]
    rw [show p.next*D = p.next*(D-1)+p.next by
      conv_lhs => rw [eqDegree]
      rw [Nat.mul_succ]]
    omega
  rcases hP with ⟨hp1,hp2,hp3,hp4⟩ | ⟨hp1,hp2⟩ | ⟨hp1,hp2,hp3⟩ | ⟨hp1,hp2⟩
  · have hc : Q.card = D+1 := by omega
    apply high_plus_one_blocks H Q (by omega) (fun u v he => hc.symm ▸ hM u v he)
      (by omega)
    rw [hc,hS,hp1,hp2,hL,hp4]
    simp
  · have hc : Q.card = D := by omega
    apply high_equal_blocks H Q (by omega) (fun u => hc.symm ▸ hmax u)
      (fun u v he => hc.symm ▸ hM u v he)
    rw [hS,hL,hm1,hp1,hc,hp2]
  · have hc : Q.card = D+1 := by omega
    apply high_plus_one_blocks H Q (by omega) (fun u v he => hc.symm ▸ hM u v he)
      (by omega)
    rw [hc,hS,hL]
    rw [hp1] at hm2
    simp only [Nat.add_sub_cancel] 
    omega
  · subst D
    exact False.elim (exception_excluded H hM hmax hp2)

#print axioms profile_to_blocks
end Graffiti324Bridge


namespace Graffiti324Bridge
open Finset ReverseResidue Graffiti324Unbarred Graffiti324Count
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem saturate_max_blocks (H : SimpleGraph V) {D : Nat}
    (hlist : (positive (degs H univ)).Perm (List.replicate (D+1) D)) :
    CenteredBlocks H := by
  classical
  let P := verticesOf H (fun d => 0 < d)
  have hpos : (positive (degs H univ)).Perm (degs H P) := by
    simpa [positive,P,verticesOf] using (degs_filter (H := H) (Q := univ) (fun d => 0 < d))
  have hP : P.card = D+1 := by
    have h := (hpos.symm.trans hlist).length_eq
    simpa [degs_length] using h
  have hDg : ∀ v ∈ P, (nbors H v).card = D := by
    intro v hv
    have hd : (nbors H v).card ∈ degs H P := by
      apply List.mem_map.mpr
      exact ⟨v,Finset.mem_toList.mpr hv,rfl⟩
    exact (List.mem_replicate.mp ((hpos.symm.trans hlist).mem_iff.mp hd)).2
  have pin {a b : V} (h : H.Adj a b) : b ∈ P :=
    (mem_verticesOf H _ b).mpr (Finset.card_pos.mpr ⟨a,(nbors_mem H b a).mpr h.symm⟩)
  intro x
  by_cases hx : x ∈ P
  · refine ⟨↑P,hx,fun _ _ _ ha => pin ha,x,hx,?_⟩
    have hs : nbors H x ⊆ P.erase x := by
      intro u hu
      have ha := (nbors_mem H x u).mp hu
      exact Finset.mem_erase.mpr ⟨ha.ne.symm,pin ha⟩
    have hCard : (P.erase x).card ≤ (nbors H x).card := by
      rw [Finset.card_erase_of_mem hx,hP,hDg x hx]
      omega
    have he := Finset.eq_of_subset_of_card_le hs hCard
    intro u hu hne
    exact (nbors_mem H x u).mp (he.symm ▸ Finset.mem_erase.mpr ⟨hne,hu⟩)
  · exact isolated_block H (fun y ha => hx (pin ha.symm))

theorem max_le_residue (H : SimpleGraph V) {D r : Nat}
    (hpeak : ∃ x, (nbors H x).card = D)
    (hM : ∀ u v, H.Adj u v → (nbors H u ∪ nbors H v).card ≤ r+1) :
    D ≤ r := by
  classical
  by_cases hd : D = 0
  · omega
  obtain ⟨x,hx⟩ := hpeak
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < (nbors H x).card by omega)
  have hxy := (nbors_mem H x y).mp hy
  have hsub : insert x (nbors H x) ⊆ nbors H x ∪ nbors H y := by
    intro w hw
    rcases Finset.mem_insert.mp hw with he | hw
    · subst w; exact Finset.mem_union_right _ ((nbors_mem H y x).mpr hxy.symm)
    · exact Finset.mem_union_left _ hw
  have hc := Finset.card_le_card hsub
  have hxx : x ∉ nbors H x := by simp [nbors_mem]
  rw [Finset.card_insert_of_notMem hxx,hx] at hc
  have hm := hM x y hxy
  omega

/-- The alternative reading, for the complementary Havel--Hakimi trace. -/
theorem unbarred_via_trace (H : SimpleGraph V) {D r : Nat}
    (hpeak : ∃ x, (nbors H x).card = D)
    (hmax : ∀ x, (nbors H x).card ≤ D)
    (htrace : FwdTo D (List.replicate r (r-1)) (degs H univ))
    (hM : ∀ u v, H.Adj u v → (nbors H u ∪ nbors H v).card ≤ r+1) :
    ∀ S : Finset V, S.Nonempty → MinTD Hᶜ S → S.card = 2 := by
  classical
  intro S hS hmin
  apply minimal_TD_pair_of_blocks H _ S hS hmin
  by_cases hsmall : r ≤ 2
  · exact small_union_blocks H (fun u v h => Nat.le_trans (hM u v h) (by omega))
  have hr : 3 ≤ r := by omega
  have hD := max_le_residue H hpeak hM
  have hdegree : ∀ x ∈ degs H (univ : Finset V), x ≤ D := by
    intro x hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
    exact hmax v
  have hupper := last_degree_bound (by omega) hdegree htrace
  have hcases : r = D ∨ r = D+1 := by omega
  obtain ⟨q,hq,hRev⟩ := reverse_forward_trace hD hr htrace
  rcases hcases with he | he
  · subst r
    have hprofile := classify_list_trace hr hRev
    apply profile_to_blocks H hr hmax hM
    unfold graphProfile
    rw [← profileOf_perm hq]
    exact hprofile
  · rw [he,show D+1-1 = D by omega] at hRev
    rcases hRev.first with hq' | ⟨_,hs,_⟩
    · subst q
      exact saturate_max_blocks H hq.symm
    · exact False.elim (no_step_from_max hs)

#print axioms unbarred_via_trace
end Graffiti324Bridge


