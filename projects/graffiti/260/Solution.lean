import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.Linarith

open Finset
open scoped BigOperators
namespace WOW
noncomputable section
local instance {α : Type*} (p : α → α → Prop) : DecidableRel p := Classical.decRel p
variable {V : Type*} [Fintype V]

omit [Fintype V] in
/-- Add a collection of fresh pendant vertices at a common center. -/
lemma extend_by_fresh_leaves {G F : SimpleGraph V} (hf : F ≤ G)
    (hfa : F.IsAcyclic) (c : V) (R : Finset V)
    (hr : ∀ v ∈ R, G.Adj c v ∧ v ∉ F.support) :
    ∃ H : SimpleGraph V, F ≤ H ∧ H ≤ G ∧ H.IsAcyclic ∧
      (∀ v ∈ R, H.Adj c v) ∧
      (∀ v, v ∈ H.support → v ∈ F.support ∨ v = c ∨ v ∈ R) := by
  classical
  induction R using Finset.induction_on with
  | empty => exact ⟨F, le_rfl, hf, hfa, by simp, by tauto⟩
  | @insert v R hv ih =>
    obtain ⟨J, hfJ, hJG, hJa, hJr, hJsp⟩ := ih (by
      intro w hw
      exact hr w (Finset.mem_insert_of_mem hw))
    obtain ⟨hcv, hvF⟩ := hr v (Finset.mem_insert_self _ _)
    have hvJ : v ∉ J.support := fun h => (hJsp v h).elim hvF (fun k => k.elim hcv.ne.symm hv)
    have hreach : ¬ J.Reachable v c :=
      fun h => hvJ (SimpleGraph.mem_support_of_reachable hcv.ne.symm h)
    let H := J ⊔ SimpleGraph.edge v c
    have hle : H ≤ G := sup_le hJG ((SimpleGraph.edge_le_iff G).2 (Or.inr hcv.symm))
    refine ⟨H, hfJ.trans le_sup_left, hle, hJa.sup_edge_of_not_reachable hreach, ?_, ?_⟩
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact Or.inr ((SimpleGraph.edge_adj ..).2 ⟨Or.inr ⟨rfl, rfl⟩, hcv.ne⟩)
      · exact Or.inl (hJr w hw)
    · intro w hw
      obtain ⟨u, hu⟩ := (SimpleGraph.mem_support H).1 hw
      change J.Adj w u ∨ (SimpleGraph.edge v c).Adj w u at hu
      rcases hu with hu | hu
      · rcases hJsp w ((SimpleGraph.mem_support J).2 ⟨u, hu⟩) with hw | hw | hw
        · exact Or.inl hw
        · exact Or.inr (Or.inl hw)
        · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hw))
      · rcases (SimpleGraph.edge_adj .. |>.1 hu).1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · exact Or.inr (Or.inl rfl)


/-- Two stars are simultaneously retained in some spanning tree whenever their union is a forest. -/
lemma exists_tree_retaining_two_stars {G : SimpleGraph V} (hc : G.Connected)
    {x y : V} (hxy : x ≠ y)
    (hcommon : ∀ u v, G.Adj x u → G.Adj y u → G.Adj x v → G.Adj y v → u = v)
    (htri : G.Adj x y → ∀ u, G.Adj x u → ¬ G.Adj y u) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧
      (∀ v, G.Adj x v → T.Adj x v) ∧ (∀ v, G.Adj y v → T.Adj y v) := by
  classical
  let F := G ⊓ SimpleGraph.starGraph x
  have hf : F ≤ G := inf_le_left
  have ha : F.IsAcyclic := (SimpleGraph.isAcyclic_starGraph x).anti inf_le_right
  have hx (v : V) (hv : G.Adj x v) : F.Adj x v :=
    ⟨hv, SimpleGraph.starGraph_center_adj hv.ne⟩
  have hs (v : V) (hv : v ∈ F.support) (hne : v ≠ x) : G.Adj x v := by
    obtain ⟨w, hw⟩ := (SimpleGraph.mem_support F).1 hv
    have hvw : G.Adj v w ∧ (SimpleGraph.starGraph x).Adj v w := hw
    rcases (SimpleGraph.starGraph_adj.mp hvw.2).2 with he | he
    · exact False.elim (hne he)
    · exact he ▸ hvw.1.symm
  have hp (v : V) (hv : G.Adj y v) (he : v = x) : F.Adj y v := by
    subst v
    exact (hx y hv.symm).symm
  suffices hJ : ∃ J : SimpleGraph V, F ≤ J ∧ J ≤ G ∧ J.IsAcyclic ∧
      ∀ v, G.Adj y v → J.Adj y v by
    obtain ⟨J, hfJ, hJG, hJa, hJy⟩ := hJ
    obtain ⟨T, hJT, hTG, ht⟩ := hc.exists_isTree_le_of_le_of_isAcyclic hJG hJa
    exact ⟨T, hTG, ht, fun v hv => hJT (hfJ (hx v hv)), fun v hv => hJT (hJy v hv)⟩
  by_cases hq : ∃ q, q ≠ x ∧ G.Adj y q ∧ q ∈ F.support
  · obtain ⟨q, hqx, hyq, hqF⟩ := hq
    have hxq := hs q hqF hqx
    have hyF : y ∉ F.support := fun h => htri (hs y h hxy.symm) q hxq hyq
    obtain ⟨K, hfK, hKG, hKa, hKq, hKsp⟩ :=
      extend_by_fresh_leaves hf ha q {y} (by simpa using And.intro hyq.symm hyF)
    let R := (G.neighborFinset y).erase x |>.erase q
    have hR (v : V) (hv : v ∈ R) : G.Adj y v ∧ v ∉ K.support := by
      have ⟨hvq, hvx, hG⟩ := Finset.mem_erase.mp hv |>.imp_right Finset.mem_erase.mp
      rw [SimpleGraph.mem_neighborFinset] at hG
      refine ⟨hG, fun hk => ?_⟩
      rcases hKsp v hk with hb | he | he
      · exact hvq (hcommon v q (hs v hb hvx) hG hxq hyq)
      · exact hvq he
      · exact hG.ne.symm (Finset.mem_singleton.mp he)
    obtain ⟨J, hKJ, hJG, hJa, hJy, _⟩ := extend_by_fresh_leaves hKG hKa y R hR
    refine ⟨J, hfK.trans hKJ, hJG, hJa, fun v hv => ?_⟩
    by_cases hvx : v = x
    · exact hKJ (hfK (hp v hv hvx))
    by_cases hvq : v = q
    · subst v
      exact hKJ (hKq y (Finset.mem_singleton_self _)).symm
    · exact hJy v (by simp [R, hvq, hvx, hv])
  · let R := (G.neighborFinset y).erase x
    have hR (v : V) (hv : v ∈ R) : G.Adj y v ∧ v ∉ F.support := by
      have ⟨hvx, hvG⟩ := Finset.mem_erase.mp hv
      rw [SimpleGraph.mem_neighborFinset] at hvG
      exact ⟨hvG, fun h => hq ⟨v, hvx, hvG, h⟩⟩
    obtain ⟨J, hfJ, hJG, hJa, hJy, _⟩ := extend_by_fresh_leaves hf ha y R hR
    refine ⟨J, hfJ, hJG, hJa, fun v hv => ?_⟩
    by_cases hvx : v = x
    · exact hfJ (hp v hv hvx)
    · exact hJy v (by simp [R, hvx, hv])

#print axioms exists_tree_retaining_two_stars

def TotalDominates (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v, ∃ u ∈ S, G.Adj v u

noncomputable def leaves (T : SimpleGraph V) : Finset V :=
  univ.filter fun v => T.degree v = 1

lemma tree_leaf_degree_bound [Nontrivial V] {T : SimpleGraph V} (ht : T.IsTree)
    (S : Finset V) : 2 * S.card ≤ (∑ v ∈ S, T.degree v) + (leaves T).card := by
  classical
  have hpos (v : V) : 0 < T.degree v := by
    obtain ⟨u, hu⟩ := ht.connected.preconnected.exists_adj_of_nontrivial v
    exact hu.degree_pos_left
  have hsum :
      (∑ v ∈ S, (2 : Nat)) ≤ ∑ v ∈ S, (T.degree v + if T.degree v = 1 then 1 else 0) := by
    apply Finset.sum_le_sum
    intro v _
    have hv := hpos v
    split <;> omega
  rw [Finset.sum_add_distrib] at hsum
  have hcount :
      (∑ v ∈ S, (if T.degree v = 1 then 1 else 0 : Nat)) ≤ (leaves T).card := by
    simp only [Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_one]
    apply Finset.card_le_card
    intro v hv
    simpa [leaves] using (Finset.mem_filter.mp hv).2
  have hsc : (∑ v ∈ S, (2 : Nat)) = 2 * S.card := by simp [Nat.mul_comm]
  rw [hsc] at hsum
  omega

lemma tree_two_degree_le_leaves [Nontrivial V] {T : SimpleGraph V}
    (ht : T.IsTree) {x y : V} (hxy : x ≠ y) :
    T.degree x + T.degree y ≤ (leaves T).card + 2 := by
  classical
  let P : Finset V := {x, y}
  have hp : P.card = 2 := by simp [P, hxy]
  have hc : Pᶜ.card + 2 = Fintype.card V := by
    have := Finset.card_le_univ P
    rw [Finset.card_compl]
    omega
  have hb := tree_leaf_degree_bound ht Pᶜ
  have hd : Disjoint Pᶜ P := disjoint_compl_left
  have hs : (∑ v ∈ Pᶜ, T.degree v) + (∑ v ∈ P, T.degree v) = ∑ v, T.degree v := by
    rw [← Finset.sum_union hd, Finset.union_comm Pᶜ P, Finset.union_compl]
  have hsp : (∑ v ∈ P, T.degree v) = T.degree x + T.degree y := by
    simp [P, hxy]
  have he := ht.card_edgeFinset
  have hh := T.sum_degrees_eq_twice_card_edges
  omega

lemma tree_degree_le_leaves [Nontrivial V] {T : SimpleGraph V} (hT : T.IsTree) (v : V) :
    T.degree v ≤ (leaves T).card := by
  classical
  have hle := tree_leaf_degree_bound hT (univ.erase v)
  have hsum := T.sum_degrees_eq_twice_card_edges
  have he := hT.card_edgeFinset
  have hp : (∑ w ∈ univ.erase v, T.degree w) + T.degree v = ∑ w, T.degree w :=
    Finset.sum_erase_add _ _ (Finset.mem_univ _)
  have hcs : (univ.erase v : Finset V).card + 1 = Fintype.card V := by
    simpa only [Finset.card_univ] using Finset.card_erase_add_one (Finset.mem_univ v)
  omega

lemma degree_le_of_retained_star {G T : SimpleGraph V} (x : V)
    (h : ∀ v, G.Adj x v → T.Adj x v) : G.degree x ≤ T.degree x := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  apply Finset.card_le_card
  intro w hw
  rw [SimpleGraph.mem_neighborFinset] at hw ⊢
  exact h w hw

lemma exists_tree_with_degree_leaves [Nontrivial V] {G : SimpleGraph V}
    (hc : G.Connected) (v : V) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ G.degree v ≤ (leaves T).card := by
  classical
  let H := G ⊓ SimpleGraph.starGraph v
  have ha : H.IsAcyclic := (SimpleGraph.isAcyclic_starGraph v).anti inf_le_right
  obtain ⟨T, hHT, hTG, hTa⟩ := hc.exists_isTree_le_of_le_of_isAcyclic (H := H) inf_le_left ha
  have hd := degree_le_of_retained_star (G := G) (T := T) v
    (fun _ hw => hHT ⟨hw, SimpleGraph.starGraph_center_adj hw.ne⟩)
  exact ⟨T, hTG, hTa, hd.trans (tree_degree_le_leaves hTa v)⟩

lemma exists_four_leaf_tree_of_stars [Nontrivial V] {G : SimpleGraph V} (hc : G.Connected)
    {x y : V} (hne : x ≠ y) (hx : 3 ≤ G.degree x) (hy : 3 ≤ G.degree y)
    (hcommon : ∀ u v, G.Adj x u → G.Adj y u → G.Adj x v → G.Adj y v → u = v)
    (htri : G.Adj x y → ∀ u, G.Adj x u → ¬ G.Adj y u) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ 4 ≤ (leaves T).card := by
  obtain ⟨T, hle, ht, hx', hy'⟩ := exists_tree_retaining_two_stars hc hne hcommon htri
  have htx := degree_le_of_retained_star x hx'
  have hty := degree_le_of_retained_star y hy'
  have htxy := tree_two_degree_le_leaves ht hne
  exact ⟨T, hle, ht, by omega⟩

#print axioms exists_four_leaf_tree_of_stars

private def insideGraph (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj v u := G.Adj v u ∧ v ∈ S ∧ u ∈ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => (G.ne_of_adj h.1) rfl⟩

lemma exists_tree_retaining_domination {G : SimpleGraph V} (hc : G.Connected)
    {S : Finset V} (hs : TotalDominates G S) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ TotalDominates T S := by
  classical
  have hg (R : Finset V) (hRS : Disjoint R S) :
      ∃ F : SimpleGraph V, F ≤ G ∧ F.IsAcyclic ∧
        (∀ v, v ∈ S ∪ R → ∃ u ∈ S, F.Adj v u) ∧
        (∀ v u, F.Adj v u → v ∈ S ∪ R ∧ u ∈ S ∪ R) := by
    induction R using Finset.induction_on with
    | empty =>
      obtain ⟨F, hf, hfa, hreach⟩ := (insideGraph G S).exists_isAcyclic_reachable_eq_le
      refine ⟨F, hf.trans (fun _ _ h => h.1), hfa, ?_, ?_⟩
      · intro v hv
        simp only [Finset.union_empty] at hv
        obtain ⟨u, hu, hadj⟩ := hs v
        have hr : F.Reachable v u := by
          rw [hreach]
          exact SimpleGraph.Adj.reachable (G := insideGraph G S) ⟨hadj, hv, hu⟩
        obtain ⟨z, hz⟩ := (SimpleGraph.mem_support F).mp
          (SimpleGraph.mem_support_of_reachable hadj.ne hr)
        exact ⟨z, (hf hz).2.2, hz⟩
      · intro v u h
        simpa only [Finset.union_empty] using (hf h).2
    | @insert v R hv ih =>
      have hd : Disjoint R S := hRS.mono_left (Finset.subset_insert _ _)
      have hvS : v ∉ S := fun hvS => (Finset.disjoint_left.mp hRS) (Finset.mem_insert_self _ _) hvS
      have hvnot : v ∉ S ∪ R := fun h => (Finset.mem_union.mp h).elim hvS hv
      obtain ⟨F, hf, hfa, hdom, hsp⟩ := ih hd
      obtain ⟨u, hu, hadj⟩ := hs v
      have hnr : ¬ F.Reachable v u := by
        intro h
        obtain ⟨z, hz⟩ := (SimpleGraph.mem_support F).mp
          (SimpleGraph.mem_support_of_reachable hadj.ne h)
        exact hvnot (hsp _ _ hz).1
      let H := F ⊔ SimpleGraph.edge v u
      have hle : H ≤ G := sup_le hf ((SimpleGraph.edge_le_iff G).mpr (Or.inr hadj))
      refine ⟨H, hle, hfa.sup_edge_of_not_reachable hnr, ?_, ?_⟩
      · intro w hw
        have hwo : w = v ∨ w ∈ S ∪ R := by
          simpa [Finset.mem_union, Finset.mem_insert, or_left_comm, or_assoc] using hw
        rcases hwo with rfl | hw'
        · exact ⟨u, hu, Or.inr ((SimpleGraph.edge_adj _ _ _ _).2 ⟨Or.inl ⟨rfl, rfl⟩, hadj.ne⟩)⟩
        · obtain ⟨z, hz, h⟩ := hdom w hw'
          exact ⟨z, hz, Or.inl h⟩
      · intro x y hxy
        change F.Adj x y ∨ (SimpleGraph.edge v u).Adj x y at hxy
        rcases hxy with h | h
        · obtain ⟨hx, hy⟩ := hsp _ _ h
          have hn : S ∪ R ⊆ S ∪ insert v R :=
            Finset.union_subset_union (fun _ h => h) (Finset.subset_insert _ _)
          exact ⟨hn hx, hn hy⟩
        · rcases ((SimpleGraph.edge_adj _ _ _ _).mp h).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simp [Finset.mem_union, hu]
  obtain ⟨F, hf, hfa, hfd, _⟩ := hg Sᶜ (by simp [Finset.disjoint_left])
  obtain ⟨T, hft, ht, htree⟩ := hc.exists_isTree_le_of_le_of_isAcyclic hf hfa
  refine ⟨T, ht, htree, fun v => ?_⟩
  have hv : v ∈ S ∪ Sᶜ := by simp
  obtain ⟨u, hu, h⟩ := hfd v hv
  exact ⟨u, hu, hft h⟩

lemma card_le_sum_degree_of_domination {G : SimpleGraph V} {S : Finset V}
    (hS : TotalDominates G S) : Fintype.card V ≤ ∑ v ∈ S, G.degree v := by
  classical
  have hcover : S.biUnion (fun v => G.neighborFinset v) = univ := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true, SimpleGraph.mem_neighborFinset]
    obtain ⟨u, hu, hv⟩ := hS v
    exact ⟨u, hu, hv.symm⟩
  simpa only [hcover, Finset.card_univ, SimpleGraph.card_neighborFinset_eq_degree]
    using Finset.card_biUnion_le (s := S) (t := fun v => G.neighborFinset v)

lemma tree_domination_leaf_bound [Nontrivial V] {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset V} (hs : TotalDominates T S) :
    Fintype.card V + 2 ≤ (leaves T).card + 2 * S.card := by
  classical
  have hcov := card_le_sum_degree_of_domination hs
  have hle := tree_leaf_degree_bound hT Sᶜ
  have hsum := T.sum_degrees_eq_twice_card_edges
  have he := hT.card_edgeFinset
  have hp : (∑ v ∈ S, T.degree v) + (∑ v ∈ Sᶜ, T.degree v) = ∑ v, T.degree v := by
    have hd : Disjoint S Sᶜ := Finset.disjoint_left.mpr (by simp)
    rw [← Finset.sum_union hd, Finset.union_compl]
  have hcs : Sᶜ.card + S.card = Fintype.card V := by
    have hl : S.card ≤ Fintype.card V := Finset.card_le_univ S
    rw [Finset.card_compl]
    omega
  omega

#print axioms tree_domination_leaf_bound

def boundary (G : SimpleGraph V) (M : Finset V) : Finset V :=
  Mᶜ.filter fun v => ∃ u ∈ M, G.Adj v u

def across (G : SimpleGraph V) (A : Finset V) (v : V) : ℕ :=
  (A.filter (G.Adj v)).card

lemma mem_boundary {G : SimpleGraph V} {M : Finset V} {v : V} :
    v ∈ boundary G M ↔ v ∉ M ∧ ∃ u ∈ M, G.Adj v u := by
  classical
  simp [boundary]

lemma across_le_degree {G : SimpleGraph V} {A : Finset V} (v : V) :
    across G A v ≤ G.degree v := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_le_card (fun _ h => by simpa only [SimpleGraph.mem_neighborFinset] using (Finset.mem_filter.mp h).2)

lemma across_add_one_le_degree {G : SimpleGraph V} {A : Finset V} {v u : V}
    (h : G.Adj v u) (hu : u ∉ A) : across G A v + 1 ≤ G.degree v := by
  classical
  have hsub : insert u (A.filter (G.Adj v)) ⊆ G.neighborFinset v := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · simpa using h
    · simpa only [SimpleGraph.mem_neighborFinset] using (Finset.mem_filter.mp hw).2
  have hnot : u ∉ A.filter (G.Adj v) := fun hh => hu (Finset.mem_filter.mp hh).1
  simpa only [Finset.card_insert_of_notMem hnot, SimpleGraph.card_neighborFinset_eq_degree, across]
    using Finset.card_le_card hsub

lemma one_le_across_of_boundary {G : SimpleGraph V} {M : Finset V} {v : V}
    (hv : v ∈ boundary G M) : 1 ≤ across G M v := by
  obtain ⟨u, hu, h⟩ := (mem_boundary.mp hv).2
  exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, h⟩⟩

omit [Fintype V] in
lemma two_le_across_of_pair {G : SimpleGraph V} {M : Finset V} {x y v : V}
    (hne : x ≠ y) (hx : x ∈ M) (hy : y ∈ M) (hvx : G.Adj v x) (hvy : G.Adj v y) :
    2 ≤ across G M v := by
  classical
  have hsub : ({x,y} : Finset V) ⊆ M.filter (G.Adj v) := by
    simp [Finset.insert_subset_iff, hx, hy, hvx, hvy]
  simpa [hne, across] using Finset.card_le_card hsub

omit [Fintype V] in
lemma sum_across_comm (G : SimpleGraph V) (A B : Finset V) :
    (∑ u ∈ A, across G B u) = ∑ v ∈ B, across G A v := by
  classical
  have h (s : Finset V) (u : V) : across G s u = ∑ v ∈ s, if G.Adj u v then 1 else 0 := by
    simp [across]
  simp_rw [h]
  rw [Finset.sum_comm]
  congr 1
  ext v
  congr 1
  ext u
  by_cases hadj : G.Adj u v
  · simp [hadj, hadj.symm]
  · have hn : ¬ G.Adj v u := fun hh => hadj hh.symm
    simp [hadj, hn]

lemma boundary_card_le_cut (G : SimpleGraph V) (M : Finset V) :
    (boundary G M).card ≤ ∑ u ∈ M, across G (boundary G M) u := by
  rw [sum_across_comm]
  simpa using Finset.sum_le_sum
    (s := boundary G M) (f := fun _ => (1 : ℕ)) (fun _ h => one_le_across_of_boundary h)

lemma cut_le_three (G : SimpleGraph V) (M : Finset V)
    (hb : ∀ v ∈ M, G.degree v ≤ 3) :
    (∑ u ∈ M, across G (boundary G M) u) ≤ 3 * M.card := by
  have h := Finset.sum_le_sum (s := M) (g := fun _ => 3)
    (fun v hv => (across_le_degree (A := boundary G M) v).trans (hb v hv))
  simpa [Nat.mul_comm] using h

#print axioms boundary_card_le_cut

omit [Fintype V] in
lemma sum_two_marked (S : Finset V) (f : V → ℕ) (c : ℕ) {x y : V} (hxy : x ≠ y)
    (hx : x ∈ S) (hy : y ∈ S) (hl : ∀ v ∈ S, c ≤ f v)
    (hfx : c + 1 ≤ f x) (hfy : c + 1 ≤ f y) :
    c * S.card + 2 ≤ ∑ v ∈ S, f v := by
  classical
  have hye : y ∈ S.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
  have hsx := Finset.sum_erase_add S f hx
  have hsy := Finset.sum_erase_add (S.erase x) f hye
  let R := (S.erase x).erase y
  have hsz : R.card + 2 = S.card := by
    have ha := Finset.card_erase_add_one hx
    have hb := Finset.card_erase_add_one hye
    change R.card + 1 = (S.erase x).card at hb
    omega
  have hh : c * R.card ≤ ∑ v ∈ R, f v := by
    have hs := Finset.sum_le_sum (s := R) (f := fun _ => c) (fun v hv =>
      hl v ((Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).2))
    simpa [Nat.mul_comm] using hs
  change (∑ v ∈ R, f v) + f y = ∑ v ∈ S.erase x, f v at hsy
  have hcc : c * (R.card + 2) = c * R.card + 2 * c := by rw [Nat.mul_add, Nat.mul_comm c 2]
  rw [hsz] at hcc
  omega

lemma boundary_low_leaf_saturation {G : SimpleGraph V} {M : Finset V}
    (hdeg : ∀ v ∈ M, G.degree v ≤ 3)
    (hgap : 3 * M.card ≤ (boundary G M).card + 1) :
    (∀ x ∈ M, ∀ y ∈ M, ¬ G.Adj x y) ∧
    (∀ x ∈ M, ∀ y ∈ M, x ≠ y → 5 ≤ G.degree x + G.degree y) ∧
    (∀ x ∈ M, ∀ y ∈ M, x ≠ y → ∀ u v,
      G.Adj x u → G.Adj y u → G.Adj x v → G.Adj y v → u = v) := by
  classical
  let B := boundary G M
  let E := ∑ u ∈ M, across G B u
  have hBE : B.card ≤ E := boundary_card_le_cut G M
  have hE : E ≤ 3 * M.card := cut_le_three G M hdeg
  have hp : ∀ x ∈ M, ∀ y ∈ M, x ≠ y →
      5 ≤ across G B x + across G B y := by
    intro x hx y hy hxy
    have hye : y ∈ M.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
    let R := (M.erase x).erase y
    have hsz : R.card + 2 = M.card := by
      have ha := Finset.card_erase_add_one hx
      have hb := Finset.card_erase_add_one hye
      change R.card + 1 = (M.erase x).card at hb
      omega
    have hsum : E = (∑ v ∈ R, across G B v) + across G B y + across G B x := by
      dsimp [E,R]
      rw [Finset.sum_erase_add _ _ hye, Finset.sum_erase_add _ _ hx]
    have hh : (∑ v ∈ R, across G B v) ≤ 3 * R.card := by
      have hs := Finset.sum_le_sum (s := R) (g := fun _ => 3) (fun v hv =>
        (across_le_degree (A := B) v).trans (hdeg v
          ((Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).2)))
      simpa [Nat.mul_comm] using hs
    change 3 * M.card ≤ B.card + 1 at hgap
    omega
  have hi : ∀ x ∈ M, ∀ y ∈ M, ¬ G.Adj x y := by
    intro x hx y hy hxy
    have ha := hp x hx y hy hxy.ne
    have hb := across_add_one_le_degree (A := B) hxy (fun h => (mem_boundary.mp h).1 hy)
    have hc := across_add_one_le_degree (A := B) hxy.symm (fun h => (mem_boundary.mp h).1 hx)
    have hdx := hdeg x hx
    have hdy := hdeg y hy
    omega
  refine ⟨hi, ?_, ?_⟩
  · intro x hx y hy hn
    have := hp x hx y hy hn
    have := across_le_degree (G := G) (A := B) x
    have := across_le_degree (G := G) (A := B) y
    omega
  · intro x hx y hy hxy u v hxu hyu hxv hyv
    by_contra huv
    have hu : u ∈ B := mem_boundary.mpr ⟨fun h => hi x hx u h hxu, x, hx, hxu.symm⟩
    have hv : v ∈ B := mem_boundary.mpr ⟨fun h => hi x hx v h hxv, x, hx, hxv.symm⟩
    have hdu := two_le_across_of_pair hxy hx hy hxu.symm hyu.symm
    have hdv := two_le_across_of_pair hxy hx hy hxv.symm hyv.symm
    have hbound := sum_two_marked B (across G M) 1 huv hu hv
      (fun _ h => one_le_across_of_boundary h) hdu hdv
    have heq : E = ∑ u ∈ B, across G M u := sum_across_comm G M B
    change 3 * M.card ≤ B.card + 1 at hgap
    omega

#print axioms boundary_low_leaf_saturation

lemma exists_maximum_leaf_tree {G : SimpleGraph V} (hc : G.Connected) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧
      ∀ U : SimpleGraph V, U ≤ G → U.IsTree → (leaves U).card ≤ (leaves T).card := by
  classical
  let s : Finset (SimpleGraph V) := univ.filter fun T => T ≤ G ∧ T.IsTree
  have hne : s.Nonempty := by
    obtain ⟨T, ht, htr⟩ := hc.exists_isTree_le
    exact ⟨T, by simp [s, ht, htr]⟩
  obtain ⟨T, ht, hmax⟩ := Finset.exists_max_image s (fun U => (leaves U).card) hne
  have hT : T ≤ G ∧ T.IsTree := by simpa [s] using ht
  exact ⟨T, hT.1, hT.2, fun U hu hu' => hmax U (by simp [s, hu, hu'])⟩

def maxDegreeVertices (G : SimpleGraph V) : Finset V :=
  univ.filter fun v => ∀ u, G.degree u ≤ G.degree v

lemma mem_maxDegreeVertices {G : SimpleGraph V} {v : V} :
    v ∈ maxDegreeVertices G ↔ ∀ u, G.degree u ≤ G.degree v := by
  classical
  simp [maxDegreeVertices]

omit [Fintype V] in
lemma domination_ge_two [Nontrivial V] {G : SimpleGraph V} {S : Finset V}
    (hs : TotalDominates G S) : 2 ≤ S.card := by
  classical
  obtain ⟨r⟩ := (inferInstance : Nonempty V)
  obtain ⟨u, hu, _⟩ := hs r
  obtain ⟨v, hv, ha⟩ := hs u
  have hpair : ({u, v} : Finset V) ⊆ S := by simp [Finset.insert_subset_iff, hu, hv]
  simpa [ha.ne] using Finset.card_le_card hpair

lemma leaves_ge_two [Nontrivial V] {T : SimpleGraph V} (ht : T.IsTree) :
    2 ≤ (leaves T).card := by
  classical
  obtain ⟨v, w, hn, hv, hw⟩ := ht.exists_ne_and_degree_eq_one
  have hpair : ({v, w} : Finset V) ⊆ leaves T := by
    simp [Finset.insert_subset_iff, leaves, hv, hw]
  simpa [hn] using Finset.card_le_card hpair

theorem boundary_max_degree_bound [Nontrivial V] {G T : SimpleGraph V} (hc : G.Connected)
    (hTG : T ≤ G) (ht : T.IsTree)
    (hmax : ∀ U : SimpleGraph V, U ≤ G → U.IsTree → (leaves U).card ≤ (leaves T).card)
    {S : Finset V} (hs : TotalDominates G S) :
    2 * (boundary G (maxDegreeVertices G)).card ≤ S.card * (leaves T).card := by
  classical
  let M := maxDegreeVertices G
  let B := boundary G M
  let L := (leaves T).card
  let t := S.card
  let n := Fintype.card V
  change 2 * B.card ≤ t * L
  have ht2 : 2 ≤ t := domination_ge_two hs
  have hL2 : 2 ≤ L := leaves_ge_two ht
  have hdeg (v : V) : G.degree v ≤ L := by
    obtain ⟨U, hu, hu', hd⟩ := exists_tree_with_degree_leaves hc v
    exact hd.trans (hmax U hu hu')
  have hsmall (h : B.card ≤ L) : 2 * B.card ≤ t * L :=
    (Nat.mul_le_mul_left 2 h).trans (Nat.mul_le_mul_right L ht2)
  have hdj : Disjoint B M := Finset.disjoint_left.mpr (fun _ hv hm => (mem_boundary.mp hv).1 hm)
  have hBM : B.card + M.card ≤ n := by
    rw [← Finset.card_union_of_disjoint hdj]
    exact Finset.card_le_univ _
  have hnL : n + 2 ≤ L + 2*t := by
    obtain ⟨U, hu, hu', hd⟩ := exists_tree_retaining_domination hc hs
    exact (tree_domination_leaf_bound hu' hd).trans (Nat.add_le_add_right (hmax U hu hu') _)
  by_cases hm : 2 ≤ M.card
  · by_cases he : t = 2
    · exact hsmall (by omega)
    by_cases hlarge : 4 ≤ L
    · have hk : 0 ≤ ((t : ℤ) - 2) * ((L : ℤ) - 4) :=
        mul_nonneg (by omega) (by omega)
      zify at *
      nlinarith
    have hd3 (v : V) : G.degree v ≤ 3 := (hdeg v).trans (by omega)
    by_cases hmax3 : ∃ a : V, G.degree a = 3
    · obtain ⟨a, ha⟩ := hmax3
      have hL3 : L = 3 := by have := hdeg a; omega
      by_contra hfail
      have hE := boundary_card_le_cut G M
      have hEc := cut_le_three G M (fun v _ => hd3 v)
      change B.card ≤ ∑ u ∈ M, across G B u at hE
      change (∑ u ∈ M, across G B u) ≤ 3 * M.card at hEc
      rw [hL3] at hfail
      have hgap : 3 * M.card ≤ B.card + 1 := by omega
      obtain ⟨hi, _, hco⟩ := boundary_low_leaf_saturation (G := G) (M := M)
        (fun v _ => hd3 v) hgap
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (show 1 < M.card by omega)
      have hdx : 3 ≤ G.degree x := by simpa [ha] using (mem_maxDegreeVertices.mp hx a)
      have hdy : 3 ≤ G.degree y := by simpa [ha] using (mem_maxDegreeVertices.mp hy a)
      obtain ⟨U, hu, hu', h4⟩ := exists_four_leaf_tree_of_stars hc hxy hdx hdy
        (hco x hx y hy hxy) (fun h => False.elim (hi x hx y hy h))
      have hh := h4.trans (hmax U hu hu')
      change 4 ≤ L at hh
      omega
    · apply hsmall
      apply Finset.card_le_card
      intro v hv
      obtain ⟨hvM, u, huM, huv⟩ := mem_boundary.mp hv
      have hx (w : V) : G.degree w ≤ 2 := by
        have := hd3 w
        have : G.degree w ≠ 3 := fun h => hmax3 ⟨w,h⟩
        omega
      have hvlt : G.degree v < G.degree u := by
        by_contra hh
        apply hvM
        exact mem_maxDegreeVertices.mpr (fun z => (mem_maxDegreeVertices.mp huM z).trans (by omega))
      have hvT : T.degree v ≤ G.degree v := by
        exact degree_le_of_retained_star v (fun _ h => hTG h)
      have hp : 0 < T.degree v := by
        obtain ⟨z, hz⟩ := ht.connected.preconnected.exists_adj_of_nontrivial v
        exact hz.degree_pos_left
      have hdu := hx u
      have hh : T.degree v = 1 := by omega
      simp [leaves, hh]
  · have hms : ∀ u ∈ M, ∀ v ∈ M, u = v := by
      intro u hu v hv
      by_contra hne
      obtain h := Finset.one_lt_card.mpr ⟨u, hu, v, hv, hne⟩
      omega
    by_cases hb : B.Nonempty
    · obtain ⟨w, hw⟩ := hb
      obtain ⟨_, u, hu, _⟩ := mem_boundary.mp hw
      have hsub : B ⊆ G.neighborFinset u := by
        intro v hv
        obtain ⟨_, z, hz, hvz⟩ := mem_boundary.mp hv
        have hzu := hms z hz u hu
        subst z
        simpa only [SimpleGraph.mem_neighborFinset] using hvz.symm
      exact hsmall ((Finset.card_le_card hsub).trans (by simpa using hdeg u))
    · have hb0 : B.card = 0 := Finset.not_nonempty_iff_eq_empty.mp hb ▸ rfl
      exact hsmall (by omega)


/-- The total domination number (smallest size of a total dominating set). -/
def totalDominationNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, TotalDominates G S ∧ S.card = k}

/-- Maximum number of leaves over all spanning trees of the graph. -/
def spanningLeafNumber (G : SimpleGraph V) : ℕ :=
  (univ.filter fun T : SimpleGraph V => T ≤ G ∧ T.IsTree).sup (fun T => (leaves T).card)

lemma exists_minimum_total_dominating_set [Nontrivial V] {G : SimpleGraph V} (hc : G.Connected) :
    ∃ S : Finset V, TotalDominates G S ∧ S.card = totalDominationNumber G := by
  classical
  have hn : {k : ℕ | ∃ S : Finset V, TotalDominates G S ∧ S.card = k}.Nonempty := by
    refine ⟨Fintype.card V, univ, ?_, Finset.card_univ⟩
    intro v
    obtain ⟨u, hu⟩ := hc.preconnected.exists_adj_of_nontrivial v
    exact ⟨u, Finset.mem_univ _, hu⟩
  exact Nat.sInf_mem hn

lemma leaf_card_le_spanningLeafNumber {G T : SimpleGraph V} (h : T ≤ G) (ht : T.IsTree) :
    (leaves T).card ≤ spanningLeafNumber G := by
  classical
  unfold spanningLeafNumber
  exact Finset.le_sup (f := fun U : SimpleGraph V => (leaves U).card) (by simp [h, ht])

/-- Written on the Wall II / Graffiti.pc Conjecture 259 (February 23, 2007).
The size of the external neighborhood of the set of maximum-degree vertices,
multiplied by two, is at most the total domination number times the maximum
number of leaves in a spanning tree. -/
theorem graffiti_pc_259 [Nontrivial V] {G : SimpleGraph V} (hc : G.Connected) :
    2 * (boundary G (maxDegreeVertices G)).card ≤
      totalDominationNumber G * spanningLeafNumber G := by
  obtain ⟨T, hTG, ht, hmax⟩ := exists_maximum_leaf_tree hc
  obtain ⟨S, hs, hcard⟩ := exists_minimum_total_dominating_set hc
  have hb := (boundary_max_degree_bound hc hTG ht hmax hs).trans (Nat.mul_le_mul_left _
    (leaf_card_le_spanningLeafNumber hTG ht))
  simpa only [hcard] using hb

#print axioms graffiti_pc_259

/-- The vertices which are endpoints of pairs realizing the diameter. -/
def peripheralVertices (G : SimpleGraph V) : Finset V := by
  classical
  exact univ.filter fun v => ∃ w, ∀ x y, G.dist x y ≤ G.dist v w

lemma mem_peripheralVertices {G : SimpleGraph V} {v : V} :
    v ∈ peripheralVertices G ↔ ∃ w, ∀ x y, G.dist x y ≤ G.dist v w := by
  classical
  simp [peripheralVertices]

lemma exists_diameter_pair [Nontrivial V] (G : SimpleGraph V) (hc : G.Connected) :
    ∃ a b, a ≠ b ∧ ∀ u v, G.dist u v ≤ G.dist a b := by
  classical
  obtain ⟨⟨a,b⟩, _, hm⟩ := Finset.exists_max_image (univ : Finset (V × V))
    (fun p => G.dist p.1 p.2) Finset.univ_nonempty
  have hmax (u v : V) : G.dist u v ≤ G.dist a b := hm (u,v) (Finset.mem_univ _)
  refine ⟨a,b,fun he => ?_,hmax⟩
  obtain ⟨u, hu⟩ := exists_ne a
  have hh := hmax u a
  have hz : G.dist a b = 0 := hc.dist_eq_zero_iff.mpr he
  exact hu (hc.dist_eq_zero_iff.mp (by omega))

lemma two_le_peripheral_card [Nontrivial V] {G : SimpleGraph V} (hc : G.Connected) :
    2 ≤ (peripheralVertices G).card := by
  classical
  obtain ⟨a,b,hab,hm⟩ := exists_diameter_pair G hc
  have ha : a ∈ peripheralVertices G := mem_peripheralVertices.mpr ⟨b,hm⟩
  have hb : b ∈ peripheralVertices G := mem_peripheralVertices.mpr
    ⟨a,by simpa only [SimpleGraph.dist_comm (u := b) (v := a)] using hm⟩
  have hsub : ({a,b} : Finset V) ⊆ peripheralVertices G := by
    simp [Finset.insert_subset_iff,ha,hb]
  simpa [hab] using Finset.card_le_card hsub

lemma boundary_card_le_twice_of_degree_le_two (G : SimpleGraph V) (M : Finset V)
    (hdeg : ∀ v ∈ M, G.degree v ≤ 2) :
    (boundary G M).card ≤ 2 * M.card := by
  apply (boundary_card_le_cut G M).trans
  have h := Finset.sum_le_sum (s := M) (g := fun _ => 2)
    (fun v hv => (across_le_degree (A := boundary G M) v).trans (hdeg v hv))
  simpa [Nat.mul_comm] using h

lemma boundary_peripheral_bound_from_two_cases [Nontrivial V] {G T : SimpleGraph V}
    (hc : G.Connected) (_hTG : T ≤ G) (ht : T.IsTree)
    (hmax : ∀ U : SimpleGraph V, U ≤ G → U.IsTree → (leaves U).card ≤ (leaves T).card)
    {S : Finset V} (hs : TotalDominates G S)
    (hpath : (∀ v, G.degree v ≤ 2) → (boundary G (peripheralVertices G)).card ≤ 2)
    (hseven : Fintype.card V = 7 → (peripheralVertices G).card = 2 →
      (boundary G (peripheralVertices G)).card = 5 →
      (∀ v, G.degree v ≤ 3) →
      ∃ U : SimpleGraph V, U ≤ G ∧ U.IsTree ∧ 4 ≤ (leaves U).card) :
    2 * (boundary G (peripheralVertices G)).card ≤ S.card * (leaves T).card := by
  classical
  let M := peripheralVertices G
  let B := boundary G M
  let L := (leaves T).card
  let t := S.card
  let n := Fintype.card V
  change 2 * B.card ≤ t * L
  have ht2 : 2 ≤ t := domination_ge_two hs
  have hL2 : 2 ≤ L := leaves_ge_two ht
  have hm : 2 ≤ M.card := two_le_peripheral_card hc
  have hdeg (v : V) : G.degree v ≤ L := by
    obtain ⟨U, hu, hu', hd⟩ := exists_tree_with_degree_leaves hc v
    exact hd.trans (hmax U hu hu')
  have hsmall (h : B.card ≤ L) : 2 * B.card ≤ t * L :=
    (Nat.mul_le_mul_left 2 h).trans (Nat.mul_le_mul_right L ht2)
  have hdj : Disjoint B M := Finset.disjoint_left.mpr (fun _ hv hm => (mem_boundary.mp hv).1 hm)
  have hBM : B.card + M.card ≤ n := by
    rw [← Finset.card_union_of_disjoint hdj]
    exact Finset.card_le_univ _
  have hnL : n + 2 ≤ L + 2*t := by
    obtain ⟨U, hu, hu', hd⟩ := exists_tree_retaining_domination hc hs
    exact (tree_domination_leaf_bound hu' hd).trans (Nat.add_le_add_right (hmax U hu hu') _)
  by_cases he : t = 2
  · exact hsmall (by omega)
  by_cases hlarge : 4 ≤ L
  · have hk : 0 ≤ ((t : ℤ) - 2) * ((L : ℤ) - 4) :=
      mul_nonneg (by omega) (by omega)
    zify at *
    nlinarith
  by_cases hl2 : L = 2
  · have hd2 (v : V) : G.degree v ≤ 2 := (hdeg v).trans (by omega)
    have h := hpath hd2
    change B.card ≤ 2 at h
    exact hsmall (by omega)
  have hL3 : L = 3 := by omega
  have hd3 (v : V) : G.degree v ≤ 3 := (hdeg v).trans (by omega)
  by_contra hfail
  rw [hL3] at hfail
  have hE := boundary_card_le_cut G M
  have hEc := cut_le_three G M (fun v _ => hd3 v)
  change B.card ≤ ∑ u ∈ M, across G B u at hE
  change (∑ u ∈ M, across G B u) ≤ 3 * M.card at hEc
  have hgap : 3 * M.card ≤ B.card + 1 := by omega
  obtain ⟨hi, hp, hco⟩ := boundary_low_leaf_saturation (G := G) (M := M)
    (fun v _ => hd3 v) hgap
  have hno2 : ¬ ∃ x ∈ M, ∃ y ∈ M, x ≠ y ∧ 3 ≤ G.degree x ∧ 3 ≤ G.degree y := by
    rintro ⟨x,hx,y,hy,hxy,hdx,hdy⟩
    obtain ⟨U, hu, hu', h4⟩ := exists_four_leaf_tree_of_stars hc hxy hdx hdy
      (hco x hx y hy hxy) (fun h => False.elim (hi x hx y hy h))
    have hh := h4.trans (hmax U hu hu')
    change 4 ≤ L at hh
    omega
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp (show 1 < M.card by omega)
  have hpxy := hp x hx y hy hxy
  have hdx := hd3 x
  have hdy := hd3 y
  have hnot : ¬ (3 ≤ G.degree x ∧ 3 ≤ G.degree y) :=
    fun ⟨ha,hb⟩ => hno2 ⟨x,hx,y,hy,hxy,ha,hb⟩
  have hsub : M ⊆ ({x,y} : Finset V) := by
    intro z hz
    by_contra hh
    have hzx : z ≠ x := fun he => hh (by simp [he])
    have hzy : z ≠ y := fun he => hh (by simp [he])
    have hd := hd3 z
    have h1 := hp z hz x hx hzx
    have h2 := hp z hz y hy hzy
    have hdZ : 3 ≤ G.degree z := by omega
    by_cases ha : 3 ≤ G.degree x
    · exact hno2 ⟨z,hz,x,hx,hzx,hdZ,ha⟩
    · exact hno2 ⟨z,hz,y,hy,hzy,hdZ,by omega⟩
  have hm2 : M.card = 2 := by
    have h := Finset.card_le_card hsub
    simp [hxy] at h
    omega
  have hb5 : B.card = 5 := by
    have hh : B.card ≤ G.degree x + G.degree y := by
      have heq : M = ({x,y} : Finset V) := Finset.Subset.antisymm hsub
        (by simp [Finset.insert_subset_iff,hx,hy])
      have hsum : (∑ u ∈ M, across G B u) = across G B x + across G B y := by
        rw [heq]
        simp [hxy]
      have hax := across_le_degree (G := G) (A := B) x
      have hay := across_le_degree (G := G) (A := B) y
      omega
    omega
  have hn7 : n = 7 := by omega
  obtain ⟨U, hu, hu', h4⟩ := hseven hn7 hm2 hb5 hd3
  have hh := h4.trans (hmax U hu hu')
  change 4 ≤ L at hh
  omega

#print axioms boundary_peripheral_bound_from_two_cases

omit [Fintype V] in
lemma common_neighbor_of_dist_le_two {G : SimpleGraph V} (hc : G.Connected)
    {u v : V} (hne : u ≠ v) (hn : ¬ G.Adj u v) (hd : G.dist u v ≤ 2) :
    ∃ w, G.Adj u w ∧ G.Adj v w := by
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist u v
  cases p with
  | nil => exact (hne rfl).elim
  | cons h p =>
    cases p with
    | nil => exact (hn h).elim
    | cons h' q =>
      exact ⟨_,h,by
        have hq : q.length = 0 := by simp only [SimpleGraph.Walk.length_cons] at hp; omega
        cases q with
        | nil => exact h'.symm
        | cons hh qq => simp [SimpleGraph.Walk.length_cons] at hq⟩

lemma subset_neighbor_finset {G : SimpleGraph V} {A : Finset V} {x : V}
    (h : ∀ v ∈ A, G.Adj x v) : A ⊆ G.neighborFinset x := by
  intro v hv
  simpa only [SimpleGraph.mem_neighborFinset] using h v hv

omit [Fintype V] in
lemma dist_le_two_of_common {G : SimpleGraph V} {u v w : V}
    (hu : G.Adj u w) (hv : G.Adj v w) : G.dist u v ≤ 2 := by
  have h := G.dist_le (hu.toWalk.append hv.symm.toWalk)
  simpa using h

omit [Fintype V] in
lemma dist_le_three_of_chain {G : SimpleGraph V} {u v x y : V}
    (h1 : G.Adj u x) (h2 : G.Adj x y) (h3 : G.Adj y v) : G.dist u v ≤ 3 := by
  have h := G.dist_le ((h1.toWalk.append h2.toWalk).append h3.toWalk)
  simpa using h

lemma peripheral_diameter_of_finset_pair [Nontrivial V] {G : SimpleGraph V}
    (hc : G.Connected) {a z : V} (hne : a ≠ z)
    (hp : peripheralVertices G = {a,z}) :
    ∀ u v, G.dist u v ≤ G.dist a z := by
  classical
  obtain ⟨u,v,huv,hm⟩ := exists_diameter_pair G hc
  have hu : u ∈ peripheralVertices G := mem_peripheralVertices.mpr ⟨v,hm⟩
  have hv : v ∈ peripheralVertices G := mem_peripheralVertices.mpr
    ⟨u, by simpa only [SimpleGraph.dist_comm (u := v) (v := u)] using hm⟩
  rw [hp] at hu hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact (huv rfl).elim
  · exact hm
  · intro i j; exact (hm i j).trans_eq SimpleGraph.dist_comm
  · exact (huv rfl).elim

lemma dist_lt_diameter_of_not_peripheral {G : SimpleGraph V} {a z u : V}
    (hm : ∀ x y, G.dist x y ≤ G.dist a z)
    (hu : u ∉ peripheralVertices G) (v : V) : G.dist u v < G.dist a z := by
  by_contra hh
  exact hu (mem_peripheralVertices.mpr ⟨v, fun x y => (hm x y).trans (by omega)⟩)

#print axioms common_neighbor_of_dist_le_two

omit [Fintype V] in
lemma walk_closed_under_adjacency {G : SimpleGraph V} {P : V → Prop}
    (hclosed : ∀ u v, P u → G.Adj u v → P v) {u v : V} (p : G.Walk u v) (hu : P u) :
    P v := by
  induction p with
  | nil => exact hu
  | cons h p ih => exact ih (hclosed _ _ hu h)

lemma seven_vertex_dist_and_cover [Nontrivial V] {G : SimpleGraph V} (hc : G.Connected)
    {a z : V} (haz : a ≠ z) (hm : peripheralVertices G = {a,z})
    (hn : Fintype.card V = 7) (hb : (boundary G (peripheralVertices G)).card = 5)
    (hnaz : ¬ G.Adj a z) (hda : G.degree a = 3) (hdz : G.degree z = 2) :
    let A := G.neighborFinset a
    let C := G.neighborFinset z
    Disjoint A C ∧ (∀ v, v = a ∨ v = z ∨ v ∈ A ∨ v ∈ C) ∧
    (∀ u ∈ A, ∃ v ∈ C, G.Adj u v) ∧ (∀ v ∈ C, ∃ u ∈ A, G.Adj v u) ∧
    (∀ v ∈ C, ∀ u, G.dist v u ≤ 2) := by
  classical
  dsimp
  let A := G.neighborFinset a
  let C := G.neighborFinset z
  have hAc : A.card = 3 := by simpa [A] using hda
  have hCc : C.card = 2 := by simpa [C] using hdz
  have hma (v : V) : v ∈ A ↔ G.Adj a v := SimpleGraph.mem_neighborFinset G a v
  have hmc (v : V) : v ∈ C ↔ G.Adj z v := SimpleGraph.mem_neighborFinset G z v
  have hza : z ∉ A := fun h => hnaz ((hma _).mp h)
  have haz' : a ∉ C := fun h => hnaz ((hmc _).mp h).symm
  have haa : a ∉ A := by simp [A]
  have hzz : z ∉ C := by simp [C]
  have hB : boundary G (peripheralVertices G) = A ∪ C := by
    ext v
    rw [hm, mem_boundary, Finset.mem_union, hma, hmc]
    simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp]
    constructor
    · rintro ⟨_, ha | hz⟩
      · exact Or.inl ha.symm
      · obtain ⟨_,rfl,hz⟩ := hz; exact Or.inr hz.symm
    · intro hv
      have hne1 : v ≠ a := by
        intro h; subst v
        exact hv.elim (fun h => G.loopless.irrefl a h) (fun h => hnaz h.symm)
      have hne2 : v ≠ z := by
        intro h; subst v
        exact hv.elim hnaz (fun h => G.loopless.irrefl z h)
      exact ⟨fun hh => hh.elim hne1 hne2, hv.elim (fun h => Or.inl h.symm) (fun h => Or.inr ⟨z,rfl,h.symm⟩)⟩
  rw [hB] at hb
  have hdis : Disjoint A C := by
    apply (Finset.disjoint_iff_inter_eq_empty).mpr
    apply Finset.card_eq_zero.mp
    have he := Finset.card_union_add_card_inter A C
    omega
  have hcov : ∀ v, v = a ∨ v = z ∨ v ∈ A ∨ v ∈ C := by
    have hn1 : z ∉ A ∪ C := by simp [hza,hzz]
    have hn2 : a ∉ insert z (A ∪ C) := by simp [haz,haa,haz']
    have hU : insert a (insert z (A ∪ C)) = univ := by
      apply (Finset.card_eq_iff_eq_univ _).mp
      rw [Finset.card_insert_of_notMem hn2, Finset.card_insert_of_notMem hn1, hb, hn]
    intro v
    have hv : v ∈ insert a (insert z (A ∪ C)) := by rw [hU]; simp
    simpa only [Finset.mem_insert,Finset.mem_union] using hv
  have hno : ∃ u ∈ A, ∃ v ∈ C, G.Adj u v := by
    by_contra he
    have hclose (u v : V) (hu : u = a ∨ u ∈ A) (huv : G.Adj u v) : v = a ∨ v ∈ A := by
      rcases hu with rfl | hu
      · exact Or.inr ((hma _).mpr huv)
      · rcases hcov v with ha | hz | hv | hv
        · exact Or.inl ha
        · subst v
          exact False.elim ((Finset.disjoint_left.mp hdis hu) ((hmc u).mpr huv.symm))
        · exact Or.inr hv
        · exact False.elim (he ⟨u,hu,v,hv,huv⟩)
    obtain ⟨p⟩ := hc a z
    exact (walk_closed_under_adjacency hclose p (Or.inl rfl)).elim haz.symm hza
  obtain ⟨u,hu,v,hv,huv⟩ := hno
  have hd3 : G.dist a z ≤ 3 := dist_le_three_of_chain ((hma u).mp hu) huv ((hmc v).mp hv).symm
  have hmax := peripheral_diameter_of_finset_pair hc haz hm
  have hnP (w : V) (hwa : w ≠ a) (hwz : w ≠ z) : w ∉ peripheralVertices G := by
    rw [hm]
    simp [hwa,hwz]
  refine ⟨hdis,hcov,?_,?_,?_⟩
  · intro w hw
    have hwa : w ≠ a := fun he => haa (he ▸ hw)
    have hwz : w ≠ z := fun he => hza (he ▸ hw)
    have hn : ¬ G.Adj w z := fun h => (Finset.disjoint_left.mp hdis hw) ((hmc w).mpr h.symm)
    have hd := dist_lt_diameter_of_not_peripheral hmax (hnP w hwa hwz) z
    obtain ⟨q,hqw,hqz⟩ := common_neighbor_of_dist_le_two hc hwz hn (by omega)
    exact ⟨q,(hmc _).mpr hqz,hqw⟩
  · intro w hw
    have hwa : w ≠ a := fun he => haz' (he ▸ hw)
    have hwz : w ≠ z := fun he => hzz (he ▸ hw)
    have hn : ¬ G.Adj w a := fun h => (Finset.disjoint_left.mp hdis ((hma w).mpr h.symm)) hw
    have hd := dist_lt_diameter_of_not_peripheral hmax (hnP w hwa hwz) a
    obtain ⟨q,hqw,hqa⟩ := common_neighbor_of_dist_le_two hc hwa hn (by omega)
    exact ⟨q,(hma _).mpr hqa,hqw⟩
  · intro w hw u
    have hwa : w ≠ a := fun he => haz' (he ▸ hw)
    have hwz : w ≠ z := fun he => hzz (he ▸ hw)
    have hd := dist_lt_diameter_of_not_peripheral hmax (hnP w hwa hwz) u
    omega

#print axioms seven_vertex_dist_and_cover

lemma neighbors_eq_of_triplet {G : SimpleGraph V} {d a b c : V}
    (hda : G.Adj d a) (hdb : G.Adj d b) (hdc : G.Adj d c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hd : G.degree d ≤ 3) :
    G.neighborFinset d = {a,b,c} := by
  classical
  have hsub : ({a,b,c} : Finset V) ⊆ G.neighborFinset d := by
    apply subset_neighbor_finset
    intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  symm
  apply Finset.eq_of_subset_of_card_le hsub
  simpa [hab,hac,hbc] using hd

lemma triple_neighbors_degree_ge_three {G : SimpleGraph V} {d a b c : V}
    (hda : G.Adj d a) (hdb : G.Adj d b) (hdc : G.Adj d c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    3 ≤ G.degree d := by
  classical
  have hsub : ({a,b,c} : Finset V) ⊆ G.neighborFinset d := by
    apply subset_neighbor_finset
    intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  simpa [hab,hac,hbc] using Finset.card_le_card hsub

lemma four_leaves_seven_from_layout [Nontrivial V] {G : SimpleGraph V}
    (hc : G.Connected) {a z : V} (haz : a ≠ z)
    (hm : peripheralVertices G = {a,z})
    (hn : Fintype.card V = 7) (hb : (boundary G (peripheralVertices G)).card = 5)
    (hnaz : ¬ G.Adj a z) (hda : G.degree a = 3) (hdz : G.degree z = 2)
    (hdeg : ∀ v, G.degree v ≤ 3) :
    ∃ U : SimpleGraph V, U ≤ G ∧ U.IsTree ∧ 4 ≤ (leaves U).card := by
  classical
  let A := G.neighborFinset a
  let C := G.neighborFinset z
  have hAc : A.card = 3 := by simpa [A] using hda
  have hCc : C.card = 2 := by simpa [C] using hdz
  have hma (v : V) : v ∈ A ↔ G.Adj a v := SimpleGraph.mem_neighborFinset G a v
  have hmc (v : V) : v ∈ C ↔ G.Adj z v := SimpleGraph.mem_neighborFinset G z v
  have haa : a ∉ A := by simp [A]
  have hza : z ∉ A := fun h => hnaz ((hma _).mp h)
  have hazc : a ∉ C := fun h => hnaz ((hmc _).mp h).symm
  have hzz : z ∉ C := by simp [C]
  obtain ⟨hdis,hcov,haC,hcA,hshort⟩ := seven_vertex_dist_and_cover hc haz hm hn hb hnaz hda hdz
  change Disjoint A C at hdis
  change ∀ v, v = a ∨ v = z ∨ v ∈ A ∨ v ∈ C at hcov
  change ∀ u ∈ A, ∃ v ∈ C, G.Adj u v at haC
  change ∀ v ∈ C, ∃ u ∈ A, G.Adj v u at hcA
  change ∀ v ∈ C, ∀ u, G.dist v u ≤ 2 at hshort
  have hedge {x y w : V} (hx : x ∈ C) (hy : y ∈ C)
      (hxy : x ≠ y) (hw : w ∈ A) (h1 : G.Adj w x) (h2 : G.Adj w y) :
      ∃ U : SimpleGraph V, U ≤ G ∧ U.IsTree ∧ 4 ≤ (leaves U).card := by
    have hwa := (hma w).mp hw
    have hax : a ≠ x := fun he => hazc (he.symm ▸ hx)
    have hay : a ≠ y := fun he => hazc (he.symm ▸ hy)
    have hwdeg := triple_neighbors_degree_ge_three hwa.symm h1 h2 hax hay hxy
    have hset := neighbors_eq_of_triplet hwa.symm h1 h2 hax hay hxy (hdeg w)
    have hnc (q : V) (ha : G.Adj a q) (hh : G.Adj w q) : False := by
      have hq : q ∈ ({a,x,y} : Finset V) := by
        rw [← hset]; simpa using hh
      have hqa := (hma q).mpr ha
      simp only [Finset.mem_insert,Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · exact haa hqa
      · exact (Finset.disjoint_left.mp hdis hqa) hx
      · exact (Finset.disjoint_left.mp hdis hqa) hy
    exact exists_four_leaf_tree_of_stars hc hwa.ne (by omega) hwdeg
      (fun u v ha hw _ _ => (hnc u ha hw).elim) (fun _ q ha hw => hnc q ha hw)
  by_cases hcommon : ∃ w ∈ A, ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ G.Adj w x ∧ G.Adj w y
  · obtain ⟨w,hw,x,hx,y,hy,hxy,h1,h2⟩ := hcommon
    exact hedge hx hy hxy hw h1 h2
  exfalso
  obtain ⟨x,y,hxy,heC⟩ := Finset.card_eq_two.mp hCc
  have hxc : x ∈ C := by simp [heC]
  have hyc : y ∈ C := by simp [heC]
  have hpick (w : V) (hw : w ∈ A) : G.Adj x w ∨ G.Adj y w := by
    obtain ⟨q,hq,hqw⟩ := haC w hw
    rw [heC] at hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact Or.inl hqw.symm
    · exact Or.inr hqw.symm
  have hexcl (w : V) (hw : w ∈ A) (hxw : G.Adj x w) : ¬ G.Adj y w :=
    fun hyw => hcommon ⟨w,hw,x,hxc,y,hyc,hxy,hxw.symm,hyw.symm⟩
  have htwo : (∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ G.Adj x u ∧ G.Adj x v) ∨
      (∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ G.Adj y u ∧ G.Adj y v) := by
    obtain ⟨u,v,w,huv,huw,hvw,he⟩ := Finset.card_eq_three.mp hAc
    have hu : u ∈ A := by simp [he]
    have hv : v ∈ A := by simp [he]
    have hw : w ∈ A := by simp [he]
    rcases hpick u hu with h1 | h1 <;> rcases hpick v hv with h2 | h2 <;>
      rcases hpick w hw with h3 | h3
    all_goals first
      | exact Or.inl ⟨u,hu,v,hv,huv,h1,h2⟩
      | exact Or.inl ⟨u,hu,w,hw,huw,h1,h3⟩
      | exact Or.inl ⟨v,hv,w,hw,hvw,h2,h3⟩
      | exact Or.inr ⟨u,hu,v,hv,huv,h1,h2⟩
      | exact Or.inr ⟨u,hu,w,hw,huw,h1,h3⟩
      | exact Or.inr ⟨v,hv,w,hw,hvw,h2,h3⟩
  have himpossible (i j : V) (hi : i ∈ C) (hj : j ∈ C) (hij : i ≠ j) (hC : C = {i,j})
      (hp : ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ G.Adj i u ∧ G.Adj i v) : False := by
    obtain ⟨u,hu,v,hv,huv,hiu,hiv⟩ := hp
    obtain ⟨w,hw,hjw⟩ := hcA j hj
    have hju : ¬ G.Adj j u := fun h =>
      hcommon ⟨u,hu,i,hi,j,hj,hij,hiu.symm,h.symm⟩
    have hjv : ¬ G.Adj j v := fun h =>
      hcommon ⟨v,hv,i,hi,j,hj,hij,hiv.symm,h.symm⟩
    have huu : u ≠ w := fun he => hju (he ▸ hjw)
    have hvv : v ≠ w := fun he => hjv (he ▸ hjw)
    have heA : A = {u,v,w} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · simp [Finset.insert_subset_iff,hu,hv,hw]
      · simp [hAc,huv,huu,hvv]
    have hzi := (hmc i).mp hi
    have hzj := (hmc j).mp hj
    have hzu : z ≠ u := fun he => hza (he.symm ▸ hu)
    have hzv : z ≠ v := fun he => hza (he.symm ▸ hv)
    have hiset := neighbors_eq_of_triplet hzi.symm hiu hiv hzu hzv huv (hdeg i)
    have hji : ¬ G.Adj j i := by
      intro h
      have hmem : j ∈ ({z,u,v} : Finset V) := by
        rw [← hiset]; simpa using h.symm
      have hjA : j ∉ A := fun hh => (Finset.disjoint_left.mp hdis hh) hj
      simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact hzz hj
      · exact hjA hu
      · exact hjA hv
    have hja : ¬ G.Adj j a := fun h => (Finset.disjoint_left.mp hdis ((hma j).mpr h.symm)) hj
    have hjonly (q : V) (hq : G.Adj j q) : q = z ∨ q = w := by
      rcases hcov q with rfl | rfl | h | h
      · exact (hja hq).elim
      · exact Or.inl rfl
      · rw [heA] at h
        simp only [Finset.mem_insert,Finset.mem_singleton] at h
        rcases h with rfl | rfl | rfl
        · exact (hju hq).elim
        · exact (hjv hq).elim
        · exact Or.inr rfl
      · rw [hC] at h
        simp only [Finset.mem_insert,Finset.mem_singleton] at h
        rcases h with rfl | rfl
        · exact (hji hq).elim
        · exact (hq.ne rfl).elim
    have hju' : j ≠ u := fun he => (Finset.disjoint_left.mp hdis hu) (he ▸ hj)
    have hjv' : j ≠ v := fun he => (Finset.disjoint_left.mp hdis hv) (he ▸ hj)
    obtain ⟨q,hjq,huq⟩ := common_neighbor_of_dist_le_two hc hju' hju (hshort j hj u)
    obtain ⟨r,hjr,hvr⟩ := common_neighbor_of_dist_le_two hc hjv' hjv (hshort j hj v)
    have hqu : q = w := (hjonly q hjq).resolve_left (fun he =>
      (Finset.disjoint_left.mp hdis hu) ((hmc u).mpr (he ▸ huq.symm)))
    have hrv : r = w := (hjonly r hjr).resolve_left (fun he =>
      (Finset.disjoint_left.mp hdis hv) ((hmc v).mpr (he ▸ hvr.symm)))
    subst q
    subst r
    have hwu' := huq.symm
    have hwv' := hvr.symm
    have hwa := (hma w).mp hw
    have hja' : a ≠ j := fun he => hazc (he.symm ▸ hj)
    have hau : a ≠ u := ((hma u).mp hu).ne
    have hav : a ≠ v := ((hma v).mp hv).ne
    have hws := neighbors_eq_of_triplet hwa.symm hjw.symm hwu' hja' hau hju' (hdeg w)
    have hm : v ∈ ({a,j,u} : Finset V) := by
      rw [← hws]; simpa using hwv'
    simp [hav.symm,hjv'.symm,huv.symm] at hm
  rcases htwo with hp | hp
  · exact himpossible x y hxc hyc hxy heC hp
  · exact himpossible y x hyc hxc hxy.symm (by simpa [Finset.pair_comm] using heC) hp

#print axioms four_leaves_seven_from_layout

lemma four_leaves_of_peripheral_seven [Nontrivial V] {G : SimpleGraph V} (hc : G.Connected)
    (hn : Fintype.card V = 7) (hm : (peripheralVertices G).card = 2)
    (hb : (boundary G (peripheralVertices G)).card = 5)
    (hdeg : ∀ v, G.degree v ≤ 3) :
    ∃ U : SimpleGraph V, U ≤ G ∧ U.IsTree ∧ 4 ≤ (leaves U).card := by
  classical
  let M := peripheralVertices G
  have hg : 3 * M.card ≤ (boundary G M).card + 1 := by
    change M.card = 2 at hm
    change (boundary G M).card = 5 at hb
    omega
  obtain ⟨hI,hP,hC⟩ := boundary_low_leaf_saturation (G := G) (M := M)
    (fun v _ => hdeg v) hg
  obtain ⟨a,z,haz,hM⟩ := Finset.card_eq_two.mp hm
  have hA : a ∈ M := by change a ∈ peripheralVertices G; simp [hM]
  have hZ : z ∈ M := by change z ∈ peripheralVertices G; simp [hM]
  have hi := hI a hA z hZ
  have hp := hP a hA z hZ haz
  have hc' := hC a hA z hZ haz
  have ha := hdeg a
  have hz := hdeg z
  by_cases hda : G.degree a = 3
  · by_cases hdz : G.degree z = 3
    · exact exists_four_leaf_tree_of_stars hc haz (by omega) (by omega) hc'
        (fun h => (hi h).elim)
    · exact four_leaves_seven_from_layout hc haz hM hn hb hi hda (by omega) hdeg
  · exact four_leaves_seven_from_layout hc haz.symm (by rw [hM,Finset.pair_comm]) hn hb
      (fun h => hi h.symm) (by omega) (by omega) hdeg

#print axioms four_leaves_of_peripheral_seven

lemma tree_peripheral_degree_one [Nontrivial V] {G : SimpleGraph V} (ht : G.IsTree)
    {a : V} (ha : a ∈ peripheralVertices G) : G.degree a = 1 := by
  classical
  have hc := ht.connected
  obtain ⟨z, hmax⟩ := mem_peripheralVertices.mp ha
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist a z
  have hpa := p.isPath_of_length_eq_dist hp
  obtain ⟨v,hv⟩ := hc.preconnected.exists_adj_of_nontrivial a
  have hpos := hv.degree_pos_left
  by_contra hdeg
  have hex : ∃ v, G.Adj a v ∧ v ≠ p.snd := by
    by_contra hn
    have hsub : G.neighborFinset a ⊆ {p.snd} := by
      intro v hv
      rw [SimpleGraph.mem_neighborFinset] at hv
      by_contra h
      exact hn ⟨v,hv,by simpa using h⟩
    have hh := Finset.card_le_card hsub
    simp at hh
    omega
  obtain ⟨u,hu,hus⟩ := hex
  have hn : u ∉ p.support := fun h => hus (ht.isAcyclic.eq_snd_of_adj_start hpa hu h)
  have hwalk := hpa.cons hn (h := hu.symm)
  obtain ⟨q,hq⟩ := hc.exists_walk_length_eq_dist u z
  have hqp := q.isPath_of_length_eq_dist hq
  have hqeq := congrArg Subtype.val ((ht.isAcyclic.subsingleton_path u z).elim
    (⟨q,hqp⟩ : G.Path u z) ⟨SimpleGraph.Walk.cons hu.symm p,hwalk⟩)
  change q = SimpleGraph.Walk.cons hu.symm p at hqeq
  have hh := hmax u z
  rw [hqeq,SimpleGraph.Walk.length_cons,hp] at hq
  omega

lemma tree_leaves_card_le_two_of_degree_le_two [Nontrivial V] {G : SimpleGraph V}
    (ht : G.IsTree) (hdeg : ∀ v, G.degree v ≤ 2) : (leaves G).card ≤ 2 := by
  classical
  have hpt (v : V) : G.degree v + (if G.degree v = 1 then 1 else 0) ≤ 2 := by
    by_cases h : G.degree v = 1 <;> simp [h]
    exact hdeg v
  have hs := Finset.sum_le_sum (s := (univ : Finset V)) (fun v _ => hpt v)
  rw [Finset.sum_add_distrib] at hs
  have hl : (∑ v : V, if G.degree v = 1 then 1 else 0 : ℕ) = (leaves G).card := by
    simp [leaves]
  rw [hl] at hs
  have he := ht.card_edgeFinset
  have hd := G.sum_degrees_eq_twice_card_edges
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at hs
  change (∑ v, G.degree v) + (leaves G).card ≤ Fintype.card V * 2 at hs
  omega

lemma boundary_peripheral_card_le_two_of_acyclic [Nontrivial V] {G : SimpleGraph V}
    (hc : G.Connected) (ha : G.IsAcyclic) (hdeg : ∀ v, G.degree v ≤ 2) :
    (boundary G (peripheralVertices G)).card ≤ 2 := by
  classical
  have ht : G.IsTree := ⟨hc,ha⟩
  let M := peripheralVertices G
  have hsub : M ⊆ leaves G := by
    intro v hv
    have hh := tree_peripheral_degree_one ht hv
    simp [leaves,hh]
  have hm := (Finset.card_le_card hsub).trans (tree_leaves_card_le_two_of_degree_le_two ht hdeg)
  have hb := boundary_card_le_cut G M
  have hE : (∑ u ∈ M, across G (boundary G M) u) ≤ M.card := by
    have hh := Finset.sum_le_sum (s := M) (g := fun _ => 1) (fun v hv =>
      (across_le_degree (A := boundary G M) v).trans (tree_peripheral_degree_one ht hv).le)
    simpa using hh
  exact hb.trans (hE.trans hm)

#print axioms boundary_peripheral_card_le_two_of_acyclic

omit [Fintype V] in
lemma dist_eq_of_graph_iso {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (gc : G.Connected) (hc : H.Connected) (f : G ≃g H) (u v : V) :
    H.dist (f u) (f v) = G.dist u v := by
  apply le_antisymm
  · obtain ⟨p,hp⟩ := gc.exists_walk_length_eq_dist u v
    simpa [hp] using H.dist_le (p.map f.toHom)
  · obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist (f u) (f v)
    simpa [hp] using G.dist_le (p.map f.symm.toHom)

lemma exists_cycle_iso_of_cyclic_degree_le_two {G : SimpleGraph V}
    (hc : G.Connected) (ha : ¬ G.IsAcyclic) (hd : ∀ v, G.degree v ≤ 2) :
    ∃ n : ℕ, 3 ≤ n ∧ Nonempty (SimpleGraph.cycleGraph n ≃g G) := by
  classical
  unfold SimpleGraph.IsAcyclic at ha
  push Not at ha
  obtain ⟨v,p,hp⟩ := ha
  let n := p.length
  have hn : 3 ≤ n := hp.three_le_length
  obtain ⟨f⟩ := (SimpleGraph.cycleGraph_isContained_iff hn).mpr ⟨v,p,hp,rfl⟩
  have hf (i : Fin n) :
      ((SimpleGraph.cycleGraph n).neighborFinset i).image f = G.neighborFinset (f i) := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
      rw [SimpleGraph.mem_neighborFinset] at hk ⊢
      exact f.toHom.map_rel' hk
    · have hinj : Function.Injective (fun i : Fin n => f i) := f.injective
      rw [Finset.card_image_of_injective _ hinj,
        SimpleGraph.card_neighborFinset_eq_degree,SimpleGraph.card_neighborFinset_eq_degree]
      have he : (SimpleGraph.cycleGraph n).degree i = 2 := by
        have hn' : n = (n - 3) + 3 := by omega
        revert i
        generalize n - 3 = m at hn'
        rw [hn']
        intro i
        exact SimpleGraph.cycleGraph_degree_three_le
      rw [he]
      exact hd (f i)
  have hsurj : Function.Surjective f := by
    have hne : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
    obtain ⟨i⟩ := hne
    have hcl (u w : V) (hu : ∃ j, f j = u) (huw : G.Adj u w) : ∃ j, f j = w := by
      obtain ⟨j,rfl⟩ := hu
      have hw : w ∈ G.neighborFinset (f j) := by simpa using huw
      rw [← hf j] at hw
      obtain ⟨k,hk,he⟩ := Finset.mem_image.mp hw
      exact ⟨k,he⟩
    intro w
    obtain ⟨q⟩ := hc (f i) w
    exact walk_closed_under_adjacency hcl q ⟨i,rfl⟩
  let E := Equiv.ofBijective f ⟨f.injective,hsurj⟩
  refine ⟨n,hn,⟨{ toEquiv := E, map_rel_iff' := ?_ }⟩⟩
  intro i j
  change G.Adj (f i) (f j) ↔ (SimpleGraph.cycleGraph n).Adj i j
  refine ⟨fun h => ?_, fun h => f.toHom.map_rel' h⟩
  have hj : f j ∈ G.neighborFinset (f i) := by simpa using h
  rw [← hf i] at hj
  obtain ⟨k,hk,hkj⟩ := Finset.mem_image.mp hj
  have he := f.injective hkj
  subst k
  simpa using hk

def cycle_rotate {n : ℕ} [NeZero n] (k : Fin n) :
    SimpleGraph.cycleGraph n ≃g SimpleGraph.cycleGraph n where
  toEquiv := Equiv.addRight k
  map_rel_iff' := by
    intro i j
    change (SimpleGraph.cycleGraph n).Adj (i+k) (j+k) ↔ (SimpleGraph.cycleGraph n).Adj i j
    simp only [SimpleGraph.cycleGraph_adj', add_sub_add_right_eq_sub]

#print axioms exists_cycle_iso_of_cyclic_degree_le_two

lemma boundary_peripheral_card_le_two_of_degree_le_two [Nontrivial V] {G : SimpleGraph V}
    (hc : G.Connected) (hd : ∀ v, G.degree v ≤ 2) :
    (boundary G (peripheralVertices G)).card ≤ 2 := by
  classical
  by_cases ha : G.IsAcyclic
  · exact boundary_peripheral_card_le_two_of_acyclic hc ha hd
  obtain ⟨n,hn,⟨f⟩⟩ := exists_cycle_iso_of_cyclic_degree_le_two hc ha hd
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨a,b,_,hmax⟩ := exists_diameter_pair G hc
  have hall (v : V) : v ∈ peripheralVertices G := by
    let r := cycle_rotate (f.symm v - f.symm a)
    let e : G ≃g G := f.symm.trans (r.trans f)
    have he : e a = v := by
      have hek : f.symm a + (f.symm v - f.symm a) = f.symm v := by
        rw [add_comm, sub_add_cancel]
      change f (f.symm a + (f.symm v - f.symm a)) = v
      rw [hek]
      simp
    have hed := dist_eq_of_graph_iso hc hc e a b
    rw [he] at hed
    exact mem_peripheralVertices.mpr ⟨e b, fun x y => (hmax x y).trans_eq hed.symm⟩
  have hM : peripheralVertices G = univ := Finset.eq_univ_of_forall hall
  simp [boundary,hM]

/-- Written on the Wall II / Graffiti.pc Conjecture 260 (February 23, 2007).
Twice the external neighborhood size of the peripheral vertices is at most the
total domination number times the maximum leaf count of a spanning tree. -/
theorem graffiti_pc_260 [Nontrivial V] {G : SimpleGraph V} (hc : G.Connected) :
    2 * (boundary G (peripheralVertices G)).card ≤
      totalDominationNumber G * spanningLeafNumber G := by
  obtain ⟨T,hTG,ht,hmax⟩ := exists_maximum_leaf_tree hc
  obtain ⟨S,hs,hcard⟩ := exists_minimum_total_dominating_set hc
  have h := boundary_peripheral_bound_from_two_cases hc hTG ht hmax hs
    (boundary_peripheral_card_le_two_of_degree_le_two hc) (four_leaves_of_peripheral_seven hc)
  have hb := h.trans (Nat.mul_le_mul_left _ (leaf_card_le_spanningLeafNumber hTG ht))
  simpa only [hcard] using hb

#print axioms graffiti_pc_260
end
end WOW
