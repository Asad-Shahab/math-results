import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
open Finset
open scoped BigOperators

namespace WOW305
noncomputable section
local instance {α : Type*} (p : α → Prop) : DecidablePred p := Classical.decPred p
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

def TotalDominating (T : Finset V) : Prop := ∀ v, ∃ w ∈ T, G.Adj v w

omit [Fintype V] [DecidableRel G.Adj] in
theorem closed_set_eq_univ (hG : G.Connected) {S : Set V} {a : V} (ha : a ∈ S)
    (hs : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S) :
    S = Set.univ := by
  have walk_closed (x y : V) (w : G.Walk x y) (hx : x ∈ S) : y ∈ S := by
    induction w with
    | nil => exact hx
    | @cons x z y h p ih => exact ih (hs x hx z h)
  ext b
  simp only [Set.mem_univ,iff_true]
  obtain ⟨p⟩ := hG.preconnected a b
  exact walk_closed a b p ha

theorem degree_pos_of_connected_large (hG : G.Connected) (hn : 2 < Fintype.card V) :
    ∀ v : V, 0 < G.degree v := by
  intro v
  obtain ⟨u,hu⟩ : ∃ u : V, u ≠ v := by
    by_contra! h
    have : (Finset.univ : Finset V) ⊆ {v} := by
      intro w _
      simpa using h w
    have := Finset.card_le_card this
    simp at this
    omega
  by_contra! h
  have no : ∀ w, ¬ G.Adj v w := by
    intro w hw
    have := (G.degree_pos_iff_exists_adj v).mpr ⟨w,hw⟩
    omega
  have closed := closed_set_eq_univ G hG (S := {v}) (a := v) (by simp) (by
    intro x hx w hw
    have he : x = v := by simpa using hx
    exact (no w (he ▸ hw)).elim)
  have hu' : u ∈ ({v} : Set V) := by rw [closed]; trivial
  exact hu (by simpa using hu')

theorem leaf_neighbor_unique {v u w : V} (hv : G.degree v = 1) (hvu : G.Adj v u)
    (hvw : G.Adj v w) : u = w :=
  (SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv).unique hvu hvw

theorem not_adjacent_leaves (hG : G.Connected) (hn : 2 < Fintype.card V)
    {x y : V} (hx : G.degree x = 1) (hy : G.degree y = 1) : ¬G.Adj x y := by
  intro h
  have hc := closed_set_eq_univ G hG (S := {x,y}) (a := x) (by simp) (by
    intro v hv u hu
    rcases Set.mem_insert_iff.mp hv with hv | hv
    · subst v
      have := leaf_neighbor_unique G hx hu h
      simp [this]
    · obtain rfl : v = y := Set.mem_singleton_iff.mp hv
      have := leaf_neighbor_unique G hy hu h.symm
      simp [this])
  have hsub : (Finset.univ : Finset V) ⊆ {x,y} := by
    intro v _
    have hv : v ∈ ({x,y} : Set V) := by rw [hc]; trivial
    simpa using hv
  have := Finset.card_le_card hsub
  simp [Finset.card_pair h.ne] at this
  omega


open scoped Sym2 in
theorem leaves_le_edges (hG : G.Connected) (hn : 2 < Fintype.card V) :
    (Finset.univ.filter fun v => G.degree v = 1).card ≤ G.edgeFinset.card := by
  classical
  let L := Finset.univ.filter fun v => G.degree v = 1
  let f (v : V) := if h : G.degree v = 1
    then Classical.choose (SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp h)
    else v
  have hf {v : V} (h : v ∈ L) : G.Adj v (f v) := by
    have hd : G.degree v = 1 := (Finset.mem_filter.mp h).2
    simpa only [f,dite_eq_left hd] using
      (Classical.choose_spec (SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hd)).1
  let g (v : V) := s(v,f v)
  have hinj : Set.InjOn g (↑L : Set V) := by
    intro x hx y hy h
    rcases Sym2.eq_iff.mp h with hxy | hs
    · exact hxy.1
    · have hd : G.degree x = 1 := (Finset.mem_filter.mp hx).2
      have he : G.degree y = 1 := (Finset.mem_filter.mp hy).2
      exact (not_adjacent_leaves G hG hn hd he (hs.2 ▸ hf hx)).elim
  have hsub : L.image g ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp he
    exact SimpleGraph.mem_edgeFinset.mpr (hf hv)
  simpa only [Finset.card_image_of_injOn hinj] using Finset.card_le_card hsub

/-- If a vertex has no nonleaf neighbor, connectivity forces a star. -/
theorem star_of_no_nonleaf_neighbor (hG : G.Connected) {a : V}
    (h : ∀ x, G.Adj a x → G.degree x = 1) :
    ∀ x, x ≠ a → G.Adj a x ∧ G.degree x = 1 := by
  let K : Set V := {x | x = a ∨ G.Adj a x}
  have whole := closed_set_eq_univ G hG (S := K) (a := a) (Or.inl rfl) (by
    intro x hx y hxy
    change x = a ∨ G.Adj a x at hx
    rcases hx with rfl | hax
    · exact Or.inr hxy
    · exact Or.inl (leaf_neighbor_unique G (h x hax) hxy hax.symm))
  intro x hxa
  have hx : x ∈ K := by rw [whole]; trivial
  have hax := hx.resolve_left hxa
  exact ⟨hax,h x hax⟩


def Leaves : Finset V := Finset.univ.filter fun v => G.degree v = 1

def LeafNeighbors (v : V) : Finset V := (G.neighborFinset v).filter fun x => G.degree x = 1

def Supports : Finset V := Finset.univ.filter fun v => (LeafNeighbors G v).Nonempty

@[simp] theorem mem_leaves {v : V} : v ∈ Leaves G ↔ G.degree v = 1 := by simp [Leaves]
@[simp] theorem mem_leaf_neighbors {v x : V} :
    x ∈ LeafNeighbors G v ↔ G.Adj v x ∧ G.degree x = 1 := by simp [LeafNeighbors]
@[simp] theorem mem_supports {v : V} : v ∈ Supports G ↔ (LeafNeighbors G v).Nonempty := by simp [Supports]

theorem leaves_supports_disjoint (hG : G.Connected) (hn : 2 < Fintype.card V) :
    Disjoint (Leaves G) (Supports G) := by
  refine Finset.disjoint_left.mpr ?_
  intro x hx hs
  obtain ⟨y,hy⟩ := (mem_supports G).mp hs
  obtain ⟨hxy,hy⟩ := (mem_leaf_neighbors G).mp hy
  exact not_adjacent_leaves G hG hn ((mem_leaves G).mp hx) hy hxy

theorem leaf_fiber_count :
    ∑ v ∈ Supports G, (LeafNeighbors G v).card = (Leaves G).card := by
  classical
  have disj : ((Supports G : Finset V) : Set V).PairwiseDisjoint (LeafNeighbors G) := by
    intro x _ y _ hxy
    refine Finset.disjoint_left.mpr ?_
    intro v hvx hvy
    obtain ⟨hx,hd⟩ := (mem_leaf_neighbors G).mp hvx
    obtain ⟨hy,_⟩ := (mem_leaf_neighbors G).mp hvy
    exact hxy (leaf_neighbor_unique G hd hx.symm hy.symm)
  rw [← Finset.card_biUnion disj]
  congr 1
  ext v
  constructor
  · intro h
    obtain ⟨x,_,hx⟩ := Finset.mem_biUnion.mp h
    exact (mem_leaves G).mpr ((mem_leaf_neighbors G).mp hx).2
  · intro hv
    have hd := (mem_leaves G).mp hv
    obtain ⟨x,hx,-⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hd
    have h : v ∈ LeafNeighbors G x := (mem_leaf_neighbors G).mpr ⟨hx.symm,hd⟩
    exact Finset.mem_biUnion.mpr ⟨x,(mem_supports G).mpr ⟨v,h⟩,h⟩

theorem supports_budget {B : Finset V} (hB : B ⊆ Supports G)
    (hB2 : ∀ v ∈ B, 2 ≤ (LeafNeighbors G v).card) :
    (Supports G).card + B.card ≤ (Leaves G).card := by
  classical
  have hb : (Supports G).filter (fun v => v ∈ B) = B := by
    ext x
    exact Finset.mem_filter.trans ⟨And.right,fun hx => ⟨hB hx,hx⟩⟩
  calc
    _ = ∑ v ∈ Supports G, (1+(if v ∈ B then 1 else 0)) := by
      rw [Finset.sum_add_distrib,Finset.sum_boole,hb]
      simp
    _ ≤ ∑ v ∈ Supports G,(LeafNeighbors G v).card := by
      refine Finset.sum_le_sum ?_
      intro v hv
      have hc := Finset.card_pos.mpr ((mem_supports G).mp hv)
      split_ifs with hh
      · exact hB2 v hh
      · omega
    _ = _ := leaf_fiber_count G


omit [Fintype V] [DecidableRel G.Adj] in
theorem path_length_eq_dist {x y : V} (hG : G.IsTree) (p : G.Walk x y) (hp : p.IsPath) :
    p.length = G.dist x y := by
  obtain ⟨q,hq,hql⟩ := hG.connected.exists_path_of_dist x y
  have eq : (⟨p,hp⟩ : G.Path x y) = ⟨q,hq⟩ :=
    (hG.isAcyclic.subsingleton_path x y).elim _ _
  exact (congrArg (fun a : G.Path x y => a.val.length) eq).trans hql

theorem tree_neighbors_two_distances (hG : G.IsTree) {r v : V}
    (hr : G.degree r = 1) (hv : 2 ≤ G.degree v) :
    ∃ a b, G.Adj v a ∧ G.Adj v b ∧ G.dist b r = G.dist a r + 2 := by
  classical
  have hvr : v ≠ r := by intro h; subst v; omega
  obtain ⟨p,hp,hlen⟩ := hG.connected.exists_path_of_dist v r
  have hnn : ¬p.Nil := fun h => hvr (hp.nil_iff_eq.mp h)
  have hpa := p.adj_snd hnn
  have hx : ∃ b, G.Adj v b ∧ b ≠ p.snd := by
    by_contra! h
    have d1 := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
      (show ∃! z, G.Adj v z from ⟨p.snd,hpa,fun b hb => h b hb⟩)
    omega
  obtain ⟨b,hb,hbne⟩ := hx
  have hbS : b ∉ p.support := fun hm =>
    hbne (hG.isAcyclic.eq_snd_of_adj_start hp hb hm)
  have hpath := hp.cons hbS (h := hb.symm)
  have hap := path_length_eq_dist G hG p.tail hp.tail
  have hbp := path_length_eq_dist G hG (p.cons hb.symm) hpath
  have hta := SimpleGraph.Walk.length_tail_add_one hnn
  simp only [SimpleGraph.Walk.length_cons] at hbp
  exact ⟨p.snd,b,hpa,hb,by omega⟩

theorem tree_two_color_domination (hG : G.IsTree) (hn : 2 < Fintype.card V) :
    ∃ T : Finset V, TotalDominating G T ∧ 2*T.card ≤ Fintype.card V+(Leaves G).card := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨r,hr⟩ := hG.exists_vert_degree_one_of_nontrivial
  let S := Supports G
  let f (v : V) : ℕ := G.dist v r / 2 % 2
  let Y := Finset.univ.filter fun v => v ∉ S ∧ f v = 0
  let Z := Finset.univ.filter fun v => v ∉ S ∧ f v ≠ 0
  have ydis : Disjoint S Y := Finset.disjoint_left.mpr fun _ hs hy =>
    (Finset.mem_filter.mp hy).2.1 hs
  have zdis : Disjoint S Z := Finset.disjoint_left.mpr fun _ hs hz =>
    (Finset.mem_filter.mp hz).2.1 hs
  have yz : Disjoint Y Z := Finset.disjoint_left.mpr fun _ hy hz =>
    (Finset.mem_filter.mp hz).2.2 (Finset.mem_filter.mp hy).2.2
  have yzsum : S.card+Y.card+Z.card = Fintype.card V := by
    have hh : S ∪ (Y ∪ Z) = Finset.univ := by
      ext v
      simp only [Finset.mem_union,Finset.mem_univ,iff_true]
      by_cases h : v ∈ S
      · exact Or.inl h
      · by_cases he : f v = 0
        · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,he⟩))
        · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,he⟩))
    have he := congrArg Finset.card hh
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨ydis,zdis⟩),
      Finset.card_union_of_disjoint yz,Finset.card_univ] at he
    omega
  have both (v : V) : (∃ w ∈ S ∪ Y,G.Adj v w) ∧ (∃ w ∈ S ∪ Z,G.Adj v w) := by
    by_cases h : ∃ w ∈ S,G.Adj v w
    · obtain ⟨w,hw,hvw⟩ := h
      exact ⟨⟨w,Finset.mem_union_left _ hw,hvw⟩,⟨w,Finset.mem_union_left _ hw,hvw⟩⟩
    push Not at h
    have hv : 2 ≤ G.degree v := by
      have hpos := degree_pos_of_connected_large G hG.connected hn v
      by_contra hlt
      have h1 : G.degree v = 1 := by omega
      obtain ⟨w,hw,-⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp h1
      exact h w ((mem_supports G).mpr ⟨v,(mem_leaf_neighbors G).mpr ⟨hw.symm,h1⟩⟩) hw
    obtain ⟨a,b,ha,hb,hEq⟩ := tree_neighbors_two_distances G hG hr hv
    have haS := fun hs => h a hs ha
    have hbS := fun hs => h b hs hb
    have hOpp : f a = 0 ↔ f b ≠ 0 := by
      dsimp [f]
      omega
    by_cases he : f a = 0
    · exact ⟨⟨a,Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,haS,he⟩),ha⟩,
        ⟨b,Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hbS,hOpp.mp he⟩),hb⟩⟩
    · have hf : f b = 0 := by by_contra hnot; exact he (hOpp.mpr hnot)
      exact ⟨⟨b,Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hbS,hf⟩),hb⟩,
        ⟨a,Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,haS,he⟩),ha⟩⟩
  have hyc : (S ∪ Y).card = S.card+Y.card := Finset.card_union_of_disjoint ydis
  have hzc : (S ∪ Z).card = S.card+Z.card := Finset.card_union_of_disjoint zdis
  have hsl : S.card ≤ (Leaves G).card := by
    have h := supports_budget G (B := ∅) (Finset.empty_subset _) (by simp)
    simpa [S] using h
  by_cases h : Y.card ≤ Z.card
  · exact ⟨S ∪ Y,fun v => (both v).1,by omega⟩
  · exact ⟨S ∪ Z,fun v => (both v).2,by omega⟩

omit [DecidableRel G.Adj] in
theorem total_domination_two_thirds (hG : G.Connected) (hn : 2 < Fintype.card V) :
    ∃ T : Finset V, TotalDominating G T ∧ 3*T.card ≤ 2*Fintype.card V := by
  classical
  obtain ⟨K,hKG,hKt⟩ := hG.exists_isTree_le
  obtain ⟨W,hW,hWc⟩ := tree_two_color_domination K hKt hn
  have lift (T : Finset V) (ht : TotalDominating K T) : TotalDominating G T := by
    intro v
    obtain ⟨w,hw,hvw⟩ := ht v
    exact ⟨w,hw,hKG hvw⟩
  let C : Finset V := Finset.univ \ Leaves K
  have hc : C.card+(Leaves K).card = Fintype.card V := by
    have h : C.card + (Leaves K).card = (Finset.univ : Finset V).card :=
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
    simpa only [Finset.card_univ] using h
  by_cases hd : TotalDominating K C
  · by_cases h : Fintype.card V ≤ 3*(Leaves K).card
    · exact ⟨C,lift C hd,by omega⟩
    · exact ⟨W,lift W hW,by omega⟩
  · unfold TotalDominating at hd
    push Not at hd
    obtain ⟨v,hv⟩ := hd
    have leaf (x : V) (hx : K.Adj v x) : K.degree x = 1 := by
      by_contra h
      have hxC : x ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hh => h ((mem_leaves K).mp hh)⟩
      exact hv x hxC hx
    have star := star_of_no_nonleaf_neighbor K hKt.connected leaf
    obtain ⟨w,hw⟩ := (K.degree_pos_iff_exists_adj v).mp (degree_pos_of_connected_large K hKt.connected hn v)
    refine ⟨{v,w},lift {v,w} ?_,?_⟩
    · intro x
      by_cases h : x = v
      · subst x
        exact ⟨w,by simp,hw⟩
      · exact ⟨v,by simp,(star x h).1.symm⟩
    · rw [Finset.card_pair hw.ne]
      omega


theorem total_from_degree (hG : G.Connected) (hn : 2 < Fintype.card V) (v : V) :
    ∃ T : Finset V, TotalDominating G T ∧ T.card ≤ Fintype.card V-G.degree v+1 := by
  classical
  let B := Finset.univ \ G.neighborFinset v
  have nn (x : V) : ∃ y, G.Adj x y :=
    (G.degree_pos_iff_exists_adj x).mp (degree_pos_of_connected_large G hG hn x)
  choose w hw using nn
  let T := insert v (B.image w)
  have ht : TotalDominating G T := by
    intro x
    by_cases h : G.Adj v x
    · exact ⟨v,Finset.mem_insert_self _ _,h.symm⟩
    · have hx : x ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
        fun hh => h (by simpa only [SimpleGraph.mem_neighborFinset] using hh)⟩
      exact ⟨w x,Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx),hw x⟩
  have hB : B.card = Fintype.card V-G.degree v := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
      SimpleGraph.card_neighborFinset_eq_degree]
  exact ⟨T,ht, (Finset.card_insert_le _ _).trans (by
    have hc : (B.image w).card ≤ B.card := Finset.card_image_le
    omega)⟩

theorem total_pair_of_universal (hG : G.Connected) (hn : 2 < Fintype.card V) (v : V)
    (hu : ∀ x, x ≠ v → G.Adj v x) :
    ∃ T : Finset V, TotalDominating G T ∧ T.card = 2 := by
  obtain ⟨w,hw⟩ := (G.degree_pos_iff_exists_adj v).mp (degree_pos_of_connected_large G hG hn v)
  refine ⟨{v,w},?_,Finset.card_pair hw.ne⟩
  intro x
  by_cases h : x = v
  · subst x
    exact ⟨w,by simp,hw⟩
  · exact ⟨v,by simp,(hu x h).symm⟩

theorem commonNeighbors_count_of_nonedge {a b : V} (h : Gᶜ.Adj a b) :
    (G.neighborFinset a ∩ G.neighborFinset b).card +
      (Gᶜ.neighborFinset a ∪ Gᶜ.neighborFinset b).card = Fintype.card V := by
  classical
  let A := G.neighborFinset a ∩ G.neighborFinset b
  let B := Gᶜ.neighborFinset a ∪ Gᶜ.neighborFinset b
  have hb : B = Finset.univ \ A := by
    ext x
    simp only [A,B,Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff,Finset.mem_univ,
      true_and,SimpleGraph.mem_neighborFinset,SimpleGraph.compl_adj]
    have hab := h.1
    have hn := h.2
    by_cases ha : a = x
    · subst x
      have hba : b ≠ a := hab.symm
      have hb : ¬G.Adj b a := fun hh => hn hh.symm
      simp [hba,hb]
    by_cases hb : b = x
    · subst x
      simp [hab,hn]
    by_cases hxa : G.Adj a x <;> by_cases hxb : G.Adj b x <;>
      simp [ha,hb,hxa,hxb]
  have hc : (Finset.univ \ A).card + A.card = (Finset.univ : Finset V).card :=
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
  rw [Finset.card_univ] at hc
  change A.card+B.card = Fintype.card V
  rw [hb]
  omega

theorem total_from_common (t : ℕ) (ht : 0 < t)
    (hcommon : ∀ {a b : V}, Gᶜ.Adj a b → t ≤ (G.neighborFinset a ∩ G.neighborFinset b).card)
    (v : V) (hnot : ∃ x, Gᶜ.Adj v x) :
    ∃ T : Finset V, TotalDominating G T ∧ T.card ≤ G.degree v-t+2 := by
  classical
  let B := G.neighborFinset v
  have hc : B.card = G.degree v := SimpleGraph.card_neighborFinset_eq_degree _ _
  have htb : t ≤ B.card := by
    obtain ⟨x,hx⟩ := hnot
    exact (hcommon hx).trans (Finset.card_le_card Finset.inter_subset_left)
  obtain ⟨D,hDB,hD⟩ := Finset.exists_subset_card_eq (show t-1 ≤ B.card by omega)
  let A := B \ D
  have ha : A.card+D.card = B.card := Finset.card_sdiff_add_card_eq_card hDB
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨insert v A,?_,(Finset.card_insert_le _ _).trans (by omega)⟩
  intro x
  by_cases hv : x = v
  · subst x
    obtain ⟨w,hw⟩ := hne
    exact ⟨w,Finset.mem_insert_of_mem hw,(by simpa only [B,SimpleGraph.mem_neighborFinset] using (Finset.mem_sdiff.mp hw).1)⟩
  by_cases h : G.Adj v x
  · exact ⟨v,Finset.mem_insert_self _ _,h.symm⟩
  have he : t ≤ (B ∩ G.neighborFinset x).card := hcommon (show Gᶜ.Adj v x from ⟨Ne.symm hv,h⟩)
  have hnsub : ¬ (B ∩ G.neighborFinset x) ⊆ D := by
    intro hh
    have := Finset.card_le_card hh
    omega
  obtain ⟨w,hw,hwD⟩ := Finset.not_subset.mp hnsub
  obtain ⟨hwB,hwx⟩ := Finset.mem_inter.mp hw
  exact ⟨w,Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hwB,hwD⟩),
    (by simpa only [SimpleGraph.mem_neighborFinset] using hwx)⟩

/-- The full domain on which the maximum in the original problem is defined. -/
theorem graffiti_pc_305_of_max (hG : G.Connected) (hn : 2 < Fintype.card V)
    (M : ℕ)
    (hM : ∀ a b, Gᶜ.Adj a b →
      (Gᶜ.neighborFinset a ∪ Gᶜ.neighborFinset b).card ≤ M)
    (attain : ∃ a b, Gᶜ.Adj a b ∧ (Gᶜ.neighborFinset a ∪ Gᶜ.neighborFinset b).card = M) :
    ∃ T : Finset V, TotalDominating G T ∧ T.card ≤ (2*M+2)/3 := by
  classical
  obtain ⟨a,b,hab,hm⟩ := attain
  have hM2 : 2 ≤ M := by
    have hh : ({a,b} : Finset V) ⊆ Gᶜ.neighborFinset a ∪ Gᶜ.neighborFinset b := by
      apply Finset.insert_subset_iff.mpr
      exact ⟨Finset.mem_union_right _ ((by simpa only [SimpleGraph.mem_neighborFinset] using hab.symm)),
        Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ ((by simpa only [SimpleGraph.mem_neighborFinset] using hab)))⟩
    simpa only [hm,Finset.card_pair hab.1] using Finset.card_le_card hh
  have hMn : M ≤ Fintype.card V := hm ▸ Finset.card_le_univ _
  by_cases ht : M = Fintype.card V
  · obtain ⟨T,hT,hTc⟩ := total_domination_two_thirds G hG hn
    exact ⟨T,hT,by omega⟩
  by_cases univ : ∃ v : V, ∀ x, x ≠ v → G.Adj v x
  · obtain ⟨v,hv⟩ := univ
    obtain ⟨T,hT,hTc⟩ := total_pair_of_universal G hG hn v hv
    exact ⟨T,hT,by omega⟩
  let t := Fintype.card V-M
  have htpos : 0 < t := by dsimp [t]; omega
  have hcommon {u v : V} (h : Gᶜ.Adj u v) :
      t ≤ (G.neighborFinset u ∩ G.neighborFinset v).card := by
    have hh := commonNeighbors_count_of_nonedge G h
    have hh' := hM u v h
    dsimp [t]
    omega
  have hNot (v : V) : ∃ x, Gᶜ.Adj v x := by
    by_contra! h
    apply univ
    refine ⟨v,fun x hx => ?_⟩
    by_contra hn
    exact h x ⟨hx.symm,hn⟩
  have dlt (v : V) : G.degree v ≤ Fintype.card V := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_le_univ _
  have dt (v : V) : t ≤ G.degree v := by
    obtain ⟨x,hx⟩ := hNot v
    have hh := (hcommon hx).trans (Finset.card_le_card Finset.inter_subset_left)
    simpa only [SimpleGraph.card_neighborFinset_eq_degree] using hh
  have twobounds (v : V) : ∃ S T : Finset V, TotalDominating G S ∧ TotalDominating G T ∧
      S.card ≤ G.degree v-t+2 ∧ T.card ≤ Fintype.card V-G.degree v+1 := by
    obtain ⟨S,hS,hs⟩ := total_from_common G t htpos hcommon v (hNot v)
    obtain ⟨T,hT,ht⟩ := total_from_degree G hG hn v
    exact ⟨S,T,hS,hT,hs,ht⟩
  by_contra! no
  have ha' (v : V) : 2*((2*M+2)/3+1) ≤ M+3 := by
    obtain ⟨S,T,hS,hT,hs,htc⟩ := twobounds v
    have hd := dlt v
    have hdt := dt v
    have h1 := no S hS
    have h2 := no T hT
    dsimp [t] at *
    omega
  have hm3 : M = 3 := by
    have hh := ha' a
    omega
  have exactD (v : V) : G.degree v = Fintype.card V-2 := by
    obtain ⟨S,T,hS,hT,hs,htc⟩ := twobounds v
    have hd := dlt v
    have hdt := dt v
    have h1 := no S hS
    have h2 := no T hT
    dsimp [t] at *
    omega
  have hCompl (v : V) : Gᶜ.degree v = 1 := by
    rw [SimpleGraph.degree_compl,exactD]
    omega
  have hh := Finset.card_union_le (Gᶜ.neighborFinset a) (Gᶜ.neighborFinset b)
  rw [hm,SimpleGraph.card_neighborFinset_eq_degree,SimpleGraph.card_neighborFinset_eq_degree,
    hCompl a,hCompl b] at hh
  omega


/-- The maximum complement-edge neighborhood cardinality (zero only for an empty edge set). -/
def ComplementEdgeNeighborhoodMax : ℕ :=
  ((Finset.univ : Finset (V × V)).filter fun p => Gᶜ.Adj p.1 p.2).sup
    (fun p => (Gᶜ.neighborFinset p.1 ∪ Gᶜ.neighborFinset p.2).card)

/-- Graffiti.pc 305: a connected graph with a nonempty complement has the asserted bound. -/
theorem graffiti_pc_305 (hG : G.Connected) (hn : 2 < Fintype.card V)
    (hne : ∃ u v, Gᶜ.Adj u v) :
    ∃ T : Finset V, TotalDominating G T ∧
      T.card ≤ (2*ComplementEdgeNeighborhoodMax G+2)/3 := by
  classical
  let E := (Finset.univ : Finset (V × V)).filter fun p => Gᶜ.Adj p.1 p.2
  let f (p : V × V) := (Gᶜ.neighborFinset p.1 ∪ Gᶜ.neighborFinset p.2).card
  have hmem {u v : V} : (u,v) ∈ E ↔ Gᶜ.Adj u v := by simp [E]
  obtain ⟨u,v,huv⟩ := hne
  obtain ⟨p,hp,hf⟩ := Finset.exists_mem_eq_sup E ⟨(u,v),hmem.mpr huv⟩ f
  apply graffiti_pc_305_of_max G hG hn (E.sup f)
  · intro u v ha
    exact Finset.le_sup (f := f) (hmem.mpr ha)
  · exact ⟨p.1,p.2,hmem.mp hp,hf.symm⟩

/-- For a complete graph the undefined maximum can be bypassed by the correct bound two. -/
theorem graffiti_pc_305_all_graphs (hG : G.Connected) (hn : 2 < Fintype.card V) :
    ∃ T : Finset V, TotalDominating G T ∧
      T.card ≤ max 2 ((2*ComplementEdgeNeighborhoodMax G+2)/3) := by
  classical
  by_cases h : ∃ u v, Gᶜ.Adj u v
  · obtain ⟨T,hT,hTc⟩ := graffiti_pc_305 G hG hn h
    exact ⟨T,hT,hTc.trans (le_max_right _ _)⟩
  · obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hu (x : V) (hx : x ≠ v) : G.Adj v x := by
      by_contra hnx
      exact h ⟨v,x,hx.symm,hnx⟩
    obtain ⟨T,hT,hTc⟩ := total_pair_of_universal G hG hn v hu
    exact ⟨T,hT,hTc.le.trans (le_max_left _ _)⟩


def TotalDominationNumber : ℕ :=
  sInf {k : ℕ | ∃ T : Finset V, TotalDominating G T ∧ T.card = k}

/-- The numerical statement in the catalogue, when the maximum exists. -/
theorem graffiti_pc_305_number (hG : G.Connected) (hn : 2 < Fintype.card V)
    (hne : ∃ u v, Gᶜ.Adj u v) :
    TotalDominationNumber G ≤ (2*ComplementEdgeNeighborhoodMax G+2)/3 := by
  obtain ⟨T,hT,hTc⟩ := graffiti_pc_305 G hG hn hne
  exact (Nat.sInf_le (show T.card ∈ {k : ℕ | ∃ T : Finset V, TotalDominating G T ∧ T.card = k}
    from ⟨T,hT,rfl⟩)).trans hTc

#print axioms graffiti_pc_305_number

#print axioms graffiti_pc_305
#print axioms graffiti_pc_305_all_graphs

#print axioms graffiti_pc_305_of_max

#print axioms total_domination_two_thirds

end
end WOW305
