import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.Linarith

open Finset
open scoped BigOperators

namespace WOW258
noncomputable section
local instance {α : Type*} (p : α → α → Prop) : DecidableRel p := Classical.decRel p
variable {V : Type*} [Fintype V]

noncomputable def evenVertices (G : SimpleGraph V) (r : V) : Finset V :=
  univ.filter fun v => G.dist v r % 2 = 0

noncomputable def leaves (T : SimpleGraph V) : Finset V := by
  classical
  exact univ.filter fun v => T.degree v = 1

omit [Fintype V] in
private lemma exists_adj_depth {G : SimpleGraph V} (hc : G.Connected) {v r : V}
    (hne : v ≠ r) : ∃ u, G.Adj v u ∧ G.dist u r + 1 = G.dist v r := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist v r
  cases p with
  | nil => exact (hne rfl).elim
  | cons hadj q =>
    rename_i u
    refine ⟨u, hadj, ?_⟩
    have hupper := G.dist_le q
    have hlower := G.dist_le (SimpleGraph.Walk.cons hadj
      (hc.exists_walk_length_eq_dist u r).choose)
    rw [SimpleGraph.Walk.length_cons, (hc.exists_walk_length_eq_dist u r).choose_spec] at hlower
    rw [SimpleGraph.Walk.length_cons] at hp
    omega

private def alternatingGraph (G : SimpleGraph V) (r : V) : SimpleGraph V where
  Adj v u := G.Adj v u ∧ (G.dist v r % 2 ≠ G.dist u r % 2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, Ne.symm h.2⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

omit [Fintype V] in
private lemma alternating_connected {G : SimpleGraph V} (hc : G.Connected) (r : V) :
    (alternatingGraph G r).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨r, fun v => ?_⟩
  suffices h : ∀ k (v : V), G.dist v r = k → (alternatingGraph G r).Reachable v r from
    (h _ _ rfl).symm
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro v hv
    by_cases hvr : v = r
    · subst v
      exact SimpleGraph.Reachable.refl _
    · obtain ⟨u, hadj, hd⟩ := exists_adj_depth hc hvr
      have h := ih (G.dist u r) (by omega) u rfl
      have ha : (alternatingGraph G r).Adj v u := ⟨hadj, by omega⟩
      exact ha.reachable.trans h


set_option linter.unusedSectionVars false in
theorem exists_tree_even_bound [Nontrivial V] {G : SimpleGraph V} (hc : G.Connected) (r : V) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧
      2 * (evenVertices G r).card + 1 ≤ Fintype.card V + (leaves T).card := by
  classical
  let A := evenVertices G r
  let B := univ.filter fun v : V => G.dist v r % 2 ≠ 0
  obtain ⟨T, hsub, ht⟩ := (alternating_connected hc r).exists_isTree_le
  have hle : T ≤ G := hsub.trans (fun _ _ h => h.1)
  refine ⟨T, hle, ht, ?_⟩
  have hbip : T.IsBipartiteWith (↑A : Set V) (↑B : Set V) := by
    constructor
    · rw [Set.disjoint_left]
      simp [A, B, evenVertices]
    · intro v u huv
      have hx : G.dist v r % 2 ≠ G.dist u r % 2 := (hsub huv).2
      simp only [Finset.mem_coe, A, B, evenVertices, mem_filter, mem_univ, true_and]
      omega
  have hsum : ∑ v ∈ A, T.degree v = T.edgeFinset.card := by
    simpa using T.isBipartiteWith_sum_degrees_eq_card_edges hbip
  have hpos (v : V) : 0 < T.degree v := by
    obtain ⟨u, hu⟩ := exists_ne v
    have ⟨z, hz, _⟩ := exists_adj_depth ht.connected hu.symm
    exact hz.degree_pos_left
  have hsumle :
      (∑ v ∈ A, (2 : Nat)) ≤ ∑ v ∈ A, (T.degree v + if T.degree v = 1 then 1 else 0) := by
    apply Finset.sum_le_sum
    intro v _
    have hv := hpos v
    split <;> omega
  rw [Finset.sum_add_distrib, hsum] at hsumle
  have hcount :
      (∑ v ∈ A, (if T.degree v = 1 then 1 else 0 : Nat)) ≤ (leaves T).card := by
    simp only [Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_one]
    exact Finset.card_le_card (by
      intro v hv
      simpa [leaves] using (Finset.mem_filter.mp hv).2)
  have he := ht.card_edgeFinset
  have hs : (∑ v ∈ A, (2 : Nat)) = 2 * A.card := by simp [Nat.mul_comm]
  rw [hs] at hsumle
  change 2 * A.card + 1 ≤ Fintype.card V + (leaves T).card
  omega

#print axioms exists_tree_even_bound

def IsTotalDominating (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v : V, ∃ u ∈ S, G.Adj v u

private def insideGraph (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj v u := G.Adj v u ∧ v ∈ S ∧ u ∈ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => (G.ne_of_adj h.1) rfl⟩

theorem exists_tree_retaining_domination {G : SimpleGraph V} (hc : G.Connected)
    {S : Finset V} (hs : IsTotalDominating G S) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ IsTotalDominating T S := by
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

#print axioms exists_tree_retaining_domination

theorem card_le_sum_degree_of_domination {G : SimpleGraph V} {S : Finset V}
    (hS : IsTotalDominating G S) :
    Fintype.card V ≤ ∑ v ∈ S, G.degree v := by
  classical
  have h : (univ : Finset V) ⊆ S.biUnion (fun v => G.neighborFinset v) := by
    intro a _
    obtain ⟨v, hv, ha⟩ := hS a
    exact Finset.mem_biUnion.mpr ⟨v, hv, by simpa using ha.symm⟩
  simpa only [Finset.card_univ, SimpleGraph.card_neighborFinset_eq_degree] using
    (Finset.card_le_card h).trans (Finset.card_biUnion_le (s := S) (t := fun v => G.neighborFinset v))

private lemma leaf_degree_bound [Nontrivial V] {T : SimpleGraph V} (hT : T.IsTree)
    (S : Finset V) :
    2 * S.card ≤ (∑ v ∈ S, T.degree v) + (leaves T).card := by
  classical
  have hpos (v : V) : 0 < T.degree v := by
    obtain ⟨u, hu⟩ := exists_ne v
    have ⟨z, hz, _⟩ := exists_adj_depth hT.connected hu.symm
    exact hz.degree_pos_left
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

theorem tree_domination_leaf_bound [Nontrivial V] {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset V} (hs : IsTotalDominating T S) :
    Fintype.card V + 2 ≤ (leaves T).card + 2 * S.card := by
  classical
  have hcov := card_le_sum_degree_of_domination hs
  have hle := leaf_degree_bound hT Sᶜ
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

theorem tree_degree_le_leaves [Nontrivial V] {T : SimpleGraph V} (hT : T.IsTree) (v : V) :
    T.degree v ≤ (leaves T).card := by
  classical
  have hle := leaf_degree_bound hT (univ.erase v)
  have hsum := T.sum_degrees_eq_twice_card_edges
  have he := hT.card_edgeFinset
  have hp : (∑ w ∈ univ.erase v, T.degree w) + T.degree v = ∑ w, T.degree w := by
    exact Finset.sum_erase_add _ _ (Finset.mem_univ _)
  have hcs : (univ.erase v : Finset V).card + 1 = Fintype.card V := by
    simpa only [Finset.card_univ] using Finset.card_erase_add_one (Finset.mem_univ v)
  omega

#print axioms tree_domination_leaf_bound

theorem exists_tree_with_degree_leaves [Nontrivial V] {G : SimpleGraph V}
    (hc : G.Connected) (v : V) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ G.degree v ≤ (leaves T).card := by
  classical
  let H := G ⊓ SimpleGraph.starGraph v
  have ha : H.IsAcyclic :=
    (SimpleGraph.isTree_starGraph v).isAcyclic.anti inf_le_right
  obtain ⟨T, hHT, hTG, hTa⟩ := hc.exists_isTree_le_of_le_of_isAcyclic (H := H) inf_le_left ha
  have hdeg : G.degree v ≤ T.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    apply Finset.card_le_card
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw ⊢
    exact hHT ⟨hw, SimpleGraph.starGraph_center_adj hw.ne⟩
  exact ⟨T, hTG, hTa, hdeg.trans (tree_degree_le_leaves hTa v)⟩

private lemma root_odd_neighbor [Nontrivial V] {G : SimpleGraph V}
    (hc : G.Connected) (r : V) : ∃ u, G.Adj u r ∧ u ∈ (evenVertices G r)ᶜ := by
  classical
  obtain ⟨u, h⟩ := hc.preconnected.exists_adj_of_nontrivial r
  exact ⟨u, h.symm, by simp [evenVertices, SimpleGraph.dist_eq_one_iff_adj.mpr h.symm]⟩

theorem even_count_lt_order [Nontrivial V] {G : SimpleGraph V} (hc : G.Connected) (r : V) :
    (evenVertices G r).card < Fintype.card V := by
  classical
  obtain ⟨u, _, hu⟩ := root_odd_neighbor hc r
  have hp : (evenVertices G r)ᶜ.card > 0 := Finset.card_pos.mpr ⟨u, hu⟩
  rw [Finset.card_compl] at hp
  omega

private lemma degree_one_of_unique {H : SimpleGraph V} {v : V}
    (h : ∃! w, H.Adj v w) : H.degree v = 1 :=
  SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr h

theorem exists_tree_of_large_even_count [Nontrivial V] {G : SimpleGraph V}
    (hc : G.Connected) (r : V)
    (h : Fintype.card V ≤ (evenVertices G r).card + 1) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ Fintype.card V ≤ (leaves T).card + 1 := by
  classical
  obtain ⟨u, huadj, hu⟩ := root_odd_neighbor hc r
  have hone : (evenVertices G r)ᶜ.card ≤ 1 := by
    rw [Finset.card_compl]
    omega
  have hunique (w : V) (hw : w ∈ (evenVertices G r)ᶜ) : w = u :=
    Finset.card_le_one_iff.mp hone hw hu
  have huni (v : V) (hvu : v ≠ u) : G.Adj v u := by
    by_cases hvr : v = r
    · subst v
      exact huadj.symm
    have hve : v ∈ evenVertices G r := by
      by_contra hv
      exact hvu (hunique v (Finset.mem_compl.mpr hv))
    obtain ⟨w, hw, hd⟩ := exists_adj_depth hc hvr
    have hodd : w ∈ (evenVertices G r)ᶜ := by
      simp only [Finset.mem_compl, evenVertices, Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [evenVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hve
      omega
    exact hunique w hodd ▸ hw
  let T := SimpleGraph.starGraph u
  have ht : T ≤ G := by
    intro x y hay
    rcases SimpleGraph.starGraph_adj.mp hay with ⟨hn, rfl | rfl⟩
    · exact (huni y hn.symm).symm
    · exact huni x hn
  refine ⟨T, ht, SimpleGraph.isTree_starGraph u, ?_⟩
  have hsub : (univ.erase u : Finset V) ⊆ leaves T := by
    intro v hv
    have hn := (Finset.mem_erase.mp hv).1
    simp only [leaves, Finset.mem_filter, Finset.mem_univ, true_and]
    apply degree_one_of_unique (H := T)
    refine ⟨u, SimpleGraph.starGraph_center_adj' hn.symm, ?_⟩
    intro z hz
    exact (SimpleGraph.starGraph_adj.mp hz).2.resolve_left hn
  have hle := Finset.card_le_card hsub
  have he : (univ.erase u : Finset V).card + 1 = Fintype.card V := by
    simpa only [Finset.card_univ] using Finset.card_erase_add_one (Finset.mem_univ u)
  omega

theorem exists_maximum_leaf_tree {G : SimpleGraph V} (hc : G.Connected) :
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

/-- Written on the Wall II, Conjecture 258, in product form. The tree attains the maximum
possible leaf count, and the bound holds for every root and every total dominating set. -/
theorem conjecture258 [Nontrivial V] {G : SimpleGraph V} (hc : G.Connected) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧
      (∀ U : SimpleGraph V, U ≤ G → U.IsTree → (leaves U).card ≤ (leaves T).card) ∧
      ∀ S : Finset V, IsTotalDominating G S → ∀ r : V,
        2 * (evenVertices G r).card ≤ S.card * (leaves T).card := by
  classical
  obtain ⟨T, hTG, ht, hmax⟩ := exists_maximum_leaf_tree hc
  refine ⟨T, hTG, ht, hmax, fun S hS r => ?_⟩
  let t := S.card
  let L := (leaves T).card
  let E := (evenVertices G r).card
  let n := Fintype.card V
  change 2 * E ≤ t * L
  have ht2 : 2 ≤ t := by
    obtain ⟨u, hu, _⟩ := hS r
    obtain ⟨v, hv, ha⟩ := hS u
    have hpair : ({u, v} : Finset V) ⊆ S := by simp [Finset.insert_subset_iff, hu, hv]
    have h := Finset.card_le_card hpair
    simpa [ha.ne, t] using h
  have hL2 : 2 ≤ L := by
    obtain ⟨v, w, hne, hv, hw⟩ := ht.exists_ne_and_degree_eq_one
    have hpair : ({v, w} : Finset V) ⊆ leaves T := by
      simp [Finset.insert_subset_iff, leaves, hv, hw]
    have h := Finset.card_le_card hpair
    simpa [hne, L] using h
  have hparity : 2 * E + 1 ≤ n + L := by
    obtain ⟨U, hu, hu', hb⟩ := exists_tree_even_bound hc r
    exact hb.trans (Nat.add_le_add_left (hmax U hu hu') n)
  have hforest : n + 2 ≤ L + 2 * t := by
    obtain ⟨U, hu, hu', hdom⟩ := exists_tree_retaining_domination hc hS
    exact (tree_domination_leaf_bound hu' hdom).trans (by
      exact Nat.add_le_add_right (hmax U hu hu') (2 * t))
  by_cases hL : L = 2
  · have hdeg (v : V) : G.degree v ≤ 2 := by
      obtain ⟨U, hu, hu', hbound⟩ := exists_tree_with_degree_leaves hc v
      exact (hbound.trans (hmax U hu hu')).trans (Nat.le_of_eq hL)
    have hn : n ≤ 2 * t := (card_le_sum_degree_of_domination hS).trans (by
      calc
        (∑ v ∈ S, G.degree v) ≤ ∑ v ∈ S, (2 : ℕ) := Finset.sum_le_sum (by aesop)
        _ = 2 * t := by simp [t, Nat.mul_comm])
    rw [hL]
    omega
  by_cases hh : t = 2
  · have he : E < n := even_count_lt_order hc r
    have hcase : n ≤ E + 1 → n ≤ L + 1 := by
      intro h
      obtain ⟨U, hu, hu', hb⟩ := exists_tree_of_large_even_count hc r h
      exact hb.trans (Nat.add_le_add_right (hmax U hu hu') 1)
    rw [hh]
    by_cases h : n ≤ E + 1
    · have := hcase h
      omega
    · omega
  have ha : 1 ≤ (t - 2) * (L - 2) := by
    simpa using Nat.mul_le_mul (show 1 ≤ t - 2 by omega) (show 1 ≤ L - 2 by omega)
  have hprod :
      (t - 2 + 2) * (L - 2 + 2) =
        (t - 2) * (L - 2) + 2 * (L - 2) + 2 * (t - 2) + 4 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm (t - 2) 2]
    omega
  rw [show t - 2 + 2 = t by omega, show L - 2 + 2 = L by omega] at hprod
  omega

#print axioms conjecture258

/-- Minimum number of vertices in a total dominating set. -/
def totalDominationNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, IsTotalDominating G S ∧ S.card = k}

/-- Maximum number of leaves over all spanning trees. -/
def spanningLeafNumber (G : SimpleGraph V) : ℕ := by
  classical
  exact (univ.filter fun T : SimpleGraph V => T ≤ G ∧ T.IsTree).sup
    (fun T => (leaves T).card)

/-- Maximum number of vertices at even distance from a vertex. -/
def evenDistanceMaximum (G : SimpleGraph V) : ℕ :=
  univ.sup fun r => (evenVertices G r).card

/-- Graffiti.pc's Written on the Wall II Conjecture 258, announced February 23, 2007.
A connected graph of order at least two satisfies
(\gamma_t(G)L_s(G)\ge 2\operatorname{even}_{\max}(G)\). -/
theorem graffiti_pc_258 [Nontrivial V] {G : SimpleGraph V} (hc : G.Connected) :
    2 * evenDistanceMaximum G ≤ totalDominationNumber G * spanningLeafNumber G := by
  classical
  obtain ⟨T, ht, htree, hmax, hbound⟩ := conjecture258 hc
  have hne : {k : ℕ | ∃ S : Finset V, IsTotalDominating G S ∧ S.card = k}.Nonempty := by
    refine ⟨Fintype.card V, univ, ?_, Finset.card_univ⟩
    intro v
    obtain ⟨u, hu⟩ := hc.preconnected.exists_adj_of_nontrivial v
    exact ⟨u, Finset.mem_univ _, hu⟩
  obtain ⟨S, hs, hcard⟩ := Nat.sInf_mem hne
  have hleaf : (leaves T).card ≤ spanningLeafNumber G := by
    unfold spanningLeafNumber
    exact Finset.le_sup (f := fun U : SimpleGraph V => (leaves U).card)
      (by simp [ht, htree])
  have hpoint (r : V) : 2 * (evenVertices G r).card ≤
      totalDominationNumber G * spanningLeafNumber G := by
    have hb := (hbound S hs r).trans (Nat.mul_le_mul_left S.card hleaf)
    change S.card = totalDominationNumber G at hcard
    simpa only [hcard] using hb
  let b := totalDominationNumber G * spanningLeafNumber G
  have hm : evenDistanceMaximum G ≤ b / 2 := by
    apply Finset.sup_le
    intro r _
    have hr := hpoint r
    change 2 * (evenVertices G r).card ≤ b at hr
    omega
  change 2 * evenDistanceMaximum G ≤ b
  omega

#print axioms graffiti_pc_258
end
end WOW258
