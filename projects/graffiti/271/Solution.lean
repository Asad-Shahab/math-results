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
def TotalDominates (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v, ∃ u ∈ S, G.Adj v u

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

/-- The total domination number (smallest size of a total dominating set). -/
def totalDominationNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, TotalDominates G S ∧ S.card = k}

lemma exists_minimum_total_dominating_set [Nontrivial V] {G : SimpleGraph V} (hc : G.Connected) :
    ∃ S : Finset V, TotalDominates G S ∧ S.card = totalDominationNumber G := by
  classical
  have hn : {k : ℕ | ∃ S : Finset V, TotalDominates G S ∧ S.card = k}.Nonempty := by
    refine ⟨Fintype.card V, univ, ?_, Finset.card_univ⟩
    intro v
    obtain ⟨u, hu⟩ := hc.preconnected.exists_adj_of_nontrivial v
    exact ⟨u, Finset.mem_univ _, hu⟩
  exact Nat.sInf_mem hn

omit [Fintype V] in
/-- No vertex of a tree can dominate more than two positions of a shortest path. -/
lemma two_neighbors_on_tree_geodesic {T : SimpleGraph V} (ht : T.IsTree)
    {a b : V} (p : T.Walk a b) (hp : p.length = T.dist a b) (v : V) :
    ((range (p.length + 1)).filter
      fun i => T.Adj v (p.getVert i)).card ≤ 2 := by
  classical
  let F := (range (p.length + 1)).filter fun i => T.Adj v (p.getVert i)
  change F.card ≤ 2
  have hbound (i j : ℕ) (hi : i ∈ F) (hj : j ∈ F) :
      j ≤ i + 2 := by
    have hiL := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hjL := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hvi := (Finset.mem_filter.mp hi).2
    have hvj := (Finset.mem_filter.mp hj).2
    have htake : (p.take i).length = i := by
      rw [SimpleGraph.Walk.take_length]
      exact min_eq_left (by omega)
    let q := ((p.take i).append (hvi.symm.toWalk.append hvj.toWalk)).append (p.drop j)
    have hq : q.length = i + 2 + (p.length - j) := by
      simp [q,htake,SimpleGraph.Walk.drop_length,Nat.add_assoc]
    have hh := T.dist_le q
    rw [← hp,hq] at hh
    omega
  have hnot (i j : ℕ) (hi : i ∈ F) (hj : j ∈ F) :
      j ≠ i + 1 := by
    intro he
    have hiL := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hjL := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hvi := (Finset.mem_filter.mp hi).2
    have hvj := (Finset.mem_filter.mp hj).2
    have hij := p.adj_getVert_succ (i := i) (by omega)
    rw [← he] at hij
    have hI := T.isIndepSet_neighborSet_of_triangleFree (ht.isAcyclic.cliqueFree (by decide)) v
    exact hI hvi hvj hij.ne hij
  by_contra hh
  obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ :=
    Finset.two_lt_card.mp (show 2 < F.card by omega)
  have h1 := hbound i j hi hj
  have h2 := hbound j i hj hi
  have h3 := hbound i k hi hk
  have h4 := hbound k i hk hi
  have h5 := hbound j k hj hk
  have h6 := hbound k j hk hj
  have h7 := hnot i j hi hj
  have h8 := hnot j i hj hi
  have h9 := hnot i k hi hk
  have h10 := hnot k i hk hi
  have h11 := hnot j k hj hk
  have h12 := hnot k j hk hj
  omega

lemma tree_distance_bound_of_totalDomination {T : SimpleGraph V} (ht : T.IsTree)
    {S : Finset V} (hs : TotalDominates T S) (a b : V) :
    T.dist a b + 1 ≤ 2 * S.card := by
  classical
  obtain ⟨p,hp⟩ := ht.connected.exists_walk_length_eq_dist a b
  let F (v : V) := (range (p.length + 1)).filter fun i => T.Adj v (p.getVert i)
  have hU : S.biUnion F = range (p.length + 1) := by
    ext i
    simp only [Finset.mem_biUnion, F, Finset.mem_filter]
    refine ⟨fun ⟨_,_,hi,_⟩ => hi, fun hi => ?_⟩
    obtain ⟨v,hv,hadj⟩ := hs (p.getVert i)
    exact ⟨v,hv,hi,hadj.symm⟩
  have hsum : (∑ v ∈ S, (F v).card) ≤ 2*S.card := by
    have hh := Finset.sum_le_sum (s := S) (g := fun _ => 2)
      (fun v _ => two_neighbors_on_tree_geodesic ht p hp v)
    simpa [F,Nat.mul_comm] using hh
  have hcover := (Finset.card_biUnion_le (s := S) (t := F)).trans hsum
  simpa [hU,hp] using hcover

lemma distance_bound_of_totalDomination {G : SimpleGraph V} (hc : G.Connected)
    {S : Finset V} (hs : TotalDominates G S) (a b : V) :
    G.dist a b + 1 ≤ 2 * S.card := by
  obtain ⟨T,hTG,ht,hT⟩ := exists_tree_retaining_domination hc hs
  have hb := tree_distance_bound_of_totalDomination ht hT a b
  have hanti := (ht.connected a b).dist_anti hTG
  omega

#print axioms distance_bound_of_totalDomination

omit [Fintype V] in
lemma dist_le_two_of_common_neighbor {G : SimpleGraph V} {u v w : V}
    (hu : G.Adj u w) (hv : G.Adj v w) : G.dist u v ≤ 2 := by
  simpa using G.dist_le (hu.toWalk.append hv.symm.toWalk)

omit [Fintype V] in
lemma distance_le_four_of_three_totalDominators {G : SimpleGraph V} (hc : G.Connected)
    {S : Finset V} (hs : TotalDominates G S) (hcard : S.card = 3) (a b : V) :
    G.dist a b ≤ 4 := by
  classical
  obtain ⟨c,hcS,hac⟩ := hs a
  obtain ⟨d,hdS,hbd⟩ := hs b
  have ht1 : G.dist a b ≤ G.dist a c + G.dist c b := hc.dist_triangle
  have ht2 : G.dist c b ≤ G.dist c d + G.dist d b := hc.dist_triangle
  have hd1 := SimpleGraph.dist_eq_one_iff_adj.mpr hac
  have hd2 := SimpleGraph.dist_eq_one_iff_adj.mpr hbd.symm
  by_contra hh
  have hcd : 2 < G.dist c d := by omega
  have hne : c ≠ d := fun he => by
    have := hc.dist_eq_zero_iff.mpr he
    omega
  have hnadj : ¬ G.Adj c d := fun he => by
    have := SimpleGraph.dist_eq_one_iff_adj.mpr he
    omega
  obtain ⟨i,hiS,hci⟩ := hs c
  obtain ⟨j,hjS,hdj⟩ := hs d
  have hcj : c ≠ j := fun he => hnadj (he ▸ hdj.symm)
  have hdi : d ≠ i := fun he => hnadj (he ▸ hci)
  have hij : i ≠ j := fun he => by
    have := dist_le_two_of_common_neighbor hci (he ▸ hdj)
    omega
  have hsub : ({c,d,i,j} : Finset V) ⊆ S := by
    simp [Finset.insert_subset_iff,hcS,hdS,hiS,hjS]
  have h := Finset.card_le_card hsub
  simp [hne,hci.ne,hcj,hdi,hdj.ne,hij,hcard] at h

lemma max_degree_pair_dist_le_two_of_two_totalDominators [Nontrivial V] {G : SimpleGraph V}
    (hc : G.Connected) {S : Finset V} (hs : TotalDominates G S) (hcard : S.card = 2)
    {a b : V} (ha : ∀ v, G.degree v ≤ G.degree a) (hb : ∀ v, G.degree v ≤ G.degree b) :
    G.dist a b ≤ 2 := by
  classical
  by_contra hh
  have hab : a ≠ b := fun he => by
    have := hc.dist_eq_zero_iff.mpr he
    omega
  have hnab : ¬ G.Adj a b := fun he => by
    have := SimpleGraph.dist_eq_one_iff_adj.mpr he
    omega
  let A := G.neighborFinset a
  let B := G.neighborFinset b
  have hdis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro w hwa hwb
    have h1 : G.Adj a w := by simpa [A] using hwa
    have h2 : G.Adj b w := by simpa [B] using hwb
    have := dist_le_two_of_common_neighbor h1 h2
    omega
  have hsub : A ∪ B ⊆ (univ : Finset V) \ {a,b} := by
    intro w hw
    have hs' : G.Adj a w ∨ G.Adj b w := by simpa [A,B] using hw
    have hna : w ≠ a := fun he => by
      subst w
      exact hs'.elim (fun h => G.loopless.irrefl _ h) (fun h => hnab h.symm)
    have hnb : w ≠ b := fun he => by
      subst w
      exact hs'.elim hnab (fun h => G.loopless.irrefl _ h)
    simp [hna,hnb]
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis] at h1
  have he : #((univ : Finset V) \ {a,b}) + 2 = Fintype.card V := by
    have hp : ({a,b}:Finset V).card = 2 := by simp [hab]
    have hs : ({a,b}:Finset V) ⊆ univ := Finset.subset_univ _
    have he := Finset.card_sdiff_add_card_eq_card hs
    simpa [hp] using he
  have h2 := card_le_sum_degree_of_domination hs
  have hsum : (∑ v ∈ S,G.degree v) ≤ S.card * G.degree a := by
    simpa using Finset.sum_le_sum (s := S) (g := fun _ => G.degree a) (fun v _ => ha v)
  have hdeg : G.degree a = G.degree b := le_antisymm (hb a) (ha b)
  rw [hcard] at hsum
  change G.degree a + G.degree b ≤ #((univ : Finset V) \ {a,b}) at h1
  omega

/-- Written on the Wall II, Graffiti.pc Conjecture 271, in squared form. -/
theorem graffiti_pc_271 [Nontrivial V] {G : SimpleGraph V} (hc : G.Connected)
    {a b : V} (ha : a ∈ maxDegreeVertices G) (hb : b ∈ maxDegreeVertices G) :
    2 * G.dist a b ≤ totalDominationNumber G ^ 2 := by
  classical
  obtain ⟨S,hs,hS⟩ := exists_minimum_total_dominating_set hc
  let t := S.card
  rw [← hS]
  change 2 * G.dist a b ≤ t ^ 2
  have ht : 2 ≤ t := domination_ge_two hs
  by_cases h2 : t = 2
  · have hh := max_degree_pair_dist_le_two_of_two_totalDominators hc hs h2
      (mem_maxDegreeVertices.mp ha) (mem_maxDegreeVertices.mp hb)
    rw [h2]
    norm_num
    omega
  by_cases h3 : t = 3
  · have hh := distance_le_four_of_three_totalDominators hc hs h3 a b
    rw [h3]
    norm_num
    omega
  have hd := distance_bound_of_totalDomination hc hs a b
  change G.dist a b + 1 ≤ 2*t at hd
  have h4 : 4 ≤ t := by omega
  have hmul := Nat.mul_le_mul_right t h4
  rw [pow_two]
  omega

#print axioms graffiti_pc_271

/-- Greatest distance between maximum-degree vertices, with value zero for a singleton set. -/
def maxDistanceBetweenMaxDegree (G : SimpleGraph V) : ℕ :=
  ((maxDegreeVertices G) ×ˢ (maxDegreeVertices G)).sup
    (fun uv => G.dist uv.1 uv.2)

/-- The exact maximum-distance formulation of Graffiti.pc Conjecture 271.
For natural t, the displayed inequality 2D ≤ t² is equivalent to t ≥ ceil(sqrt(2D)). -/
theorem graffiti_pc_271_max [Nontrivial V] {G : SimpleGraph V} (hc : G.Connected) :
    2 * maxDistanceBetweenMaxDegree G ≤ totalDominationNumber G ^ 2 := by
  classical
  have h : maxDistanceBetweenMaxDegree G ≤ totalDominationNumber G ^ 2 / 2 := by
    unfold maxDistanceBetweenMaxDegree
    apply Finset.sup_le
    intro p hp
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
    have hh := graffiti_pc_271 hc ha hb
    omega
  omega

#print axioms graffiti_pc_271_max
end
end WOW
