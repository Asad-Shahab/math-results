import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith

open Finset
open scoped BigOperators Sym2

namespace WOW315
noncomputable section
local instance {α : Type*} (p : α → Prop) : DecidablePred p := Classical.decPred p

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

def Total (S : Finset V) : Prop := ∀ v, ∃ w ∈ S, G.Adj v w

def MinimalTotal (S : Finset V) : Prop :=
  Total G S ∧ ∀ v ∈ S, ¬ Total G (S.erase v)

def WellTotal : Prop :=
  ∀ S : Finset V, MinimalTotal G S → ∀ T : Finset V, Total G T → S.card ≤ T.card

open scoped BigOperators

variable [DecidableRel G.Adj]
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

def IndependenceNumber : ℕ :=
  (Finset.univ.powerset.filter fun S : Finset V =>
    ∀ x ∈ S, ∀ y ∈ S, ¬G.Adj x y).sup Finset.card

omit [Fintype V] [DecidableRel G.Adj] in
theorem total_monotone {S T : Finset V} (hs : Total G S) (hST : S ⊆ T) :
    Total G T := by
  intro v
  obtain ⟨w,hw,hvw⟩ := hs v
  exact ⟨w,hST hw,hvw⟩

theorem minimal_is_eq {S T : Finset V} (hS : MinimalTotal G S) (hT : Total G T)
    (hTS : T ⊆ S) : S = T := by
  apply Subset.antisymm _ hTS
  intro v hv
  by_contra hvT
  apply (hS.2 v hv)
  exact total_monotone G hT (fun x hx => Finset.mem_erase.mpr
    ⟨fun he => hvT (he ▸ hx),hTS hx⟩)

omit [DecidableRel G.Adj] in
theorem total_card_two_lower (S : Finset V) (hS : Total G S) (hn : 0 < Fintype.card V) :
    2 ≤ S.card := by
  classical
  obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp hn
  obtain ⟨w,hw,_⟩ := hS v
  obtain ⟨z,hz,hwz⟩ := hS w
  have hsub : ({w,z} : Finset V) ⊆ S :=
    Finset.insert_subset_iff.mpr ⟨hw,Finset.singleton_subset_iff.mpr hz⟩
  simpa only [Finset.card_pair hwz.ne] using Finset.card_le_card hsub

theorem graffiti_pc_315 (hG : G.Connected) (hn : 1 < Fintype.card V)
    (hα : IndependenceNumber G = (Leaves G).card) : WellTotal G := by
  classical
  intro S hS T hT
  have ht := total_card_two_lower G T hT (by omega)
  have hs := total_card_two_lower G S hS.1 (by omega)
  by_cases hn' : 2 < Fintype.card V
  swap
  · have := Finset.card_le_univ S
    omega
  let K : Finset V := Finset.univ \ Leaves G
  have support_forced {A : Finset V} (hA : Total G A) (v : V) (hv : v ∈ Supports G) : v ∈ A := by
    obtain ⟨w,hw⟩ := (mem_supports G).mp hv
    obtain ⟨hvw,hd⟩ := (mem_leaf_neighbors G).mp hw
    obtain ⟨x,hx,hwx⟩ := hA w
    exact (leaf_neighbor_unique G hd hwx hvw.symm) ▸ hx
  have kn (v : V) (hv : v ∈ K) : v ∈ Supports G := by
    have hvL := (Finset.mem_sdiff.mp hv).2
    by_contra hno
    let L := insert v (Leaves G)
    have ih (a : V) (ha : a ∈ L) (b : V) (hb : b ∈ L) : ¬G.Adj a b := by
      rcases Finset.mem_insert.mp ha with he | ha
      · subst a
        rcases Finset.mem_insert.mp hb with he | hb
        · subst b; exact G.loopless.irrefl _
        · exact fun h => hno ((mem_supports G).mpr ⟨b,(mem_leaf_neighbors G).mpr ⟨h,(mem_leaves G).mp hb⟩⟩)
      · rcases Finset.mem_insert.mp hb with he | hb
        · subst b
          exact fun h => hno ((mem_supports G).mpr ⟨a,(mem_leaf_neighbors G).mpr ⟨h.symm,(mem_leaves G).mp ha⟩⟩)
        · exact not_adjacent_leaves G hG hn' ((mem_leaves G).mp ha) ((mem_leaves G).mp hb)
    have hLL : L.card ≤ IndependenceNumber G := by
      unfold IndependenceNumber
      exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),ih⟩)
    dsimp [L] at hLL
    rw [Finset.card_insert_of_notMem hvL,hα] at hLL
    omega
  by_cases hc : Total G K
  · have hKS : K ⊆ S := fun v hv => support_forced hS.1 v (kn v hv)
    have hKT : K ⊆ T := fun v hv => support_forced hT v (kn v hv)
    rw [minimal_is_eq G hS hc hKS]
    exact Finset.card_le_card hKT
  · unfold Total at hc
    push Not at hc
    obtain ⟨a,ha⟩ := hc
    have hleaf (v : V) (hv : G.Adj a v) : G.degree v = 1 := by
      by_contra hn'
      have hvK : v ∈ K := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hh => hn' ((mem_leaves G).mp hh)⟩
      exact ha v hvK hv
    have star := star_of_no_nonleaf_neighbor G hG hleaf
    obtain ⟨w,hw⟩ := (G.degree_pos_iff_exists_adj a).mp (degree_pos_of_connected_large G hG hn' a)
    have haS : a ∈ S :=
      support_forced hS.1 a ((mem_supports G).mpr ⟨w,(mem_leaf_neighbors G).mpr ⟨hw,hleaf w hw⟩⟩)
    obtain ⟨z,hzS,haz⟩ := hS.1 a
    have hP : Total G ({a,z} : Finset V) := by
      intro v
      by_cases he : v = a
      · subst v
        exact ⟨z,by simp,haz⟩
      · exact ⟨a,by simp,(star v he).1.symm⟩
    have hsubset : ({a,z} : Finset V) ⊆ S :=
      Finset.insert_subset_iff.mpr ⟨haS,Finset.singleton_subset_iff.mpr hzS⟩
    rw [minimal_is_eq G hS hP hsubset,Finset.card_pair haz.ne]
    exact ht

#print axioms graffiti_pc_315

end
end WOW315

