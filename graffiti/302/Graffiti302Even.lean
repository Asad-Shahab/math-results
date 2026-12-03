import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Powerset

namespace Graffiti302Even
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Open-neighborhood total domination. -/
def TotalDominates (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ x, ∃ y ∈ D, G.Adj x y

/-- The even-distance vertices, including the root (distance zero). -/
noncomputable def evenVertices [Fintype V] (G : SimpleGraph V) (r : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => G.dist r v % 2 = 0)

@[simp] lemma mem_evenVertices [Fintype V] {r x : V} :
    x ∈ evenVertices G r ↔ G.dist r x % 2 = 0 := by
  classical
  simp [evenVertices]

private lemma prefix_dist {a b : V} {p : G.Walk a b}
    (h : p.length = G.dist a b) {i : ℕ} (hi : i ≤ p.length) :
    G.dist a (p.getVert i) = i := by
  have h' := G.length_eq_dist_of_subwalk h (p.isSubwalk_take i)
  simpa [Walk.take_length, inf_eq_left.mpr hi] using h'.symm

/-- Every outside vertex has an even-distance neighbor on a shortest path to the root. -/
lemma even_neighbor_of_notMem [Fintype V] (hg : G.Connected) {r x : V}
    (h : x ∉ evenVertices G r) : ∃ y ∈ evenVertices G r, G.Adj x y := by
  obtain ⟨p,_,hp⟩ := hg.exists_path_of_dist r x
  have hno := (not_congr mem_evenVertices).mp h
  have hadj := p.adj_getVert_succ (i := p.length-1) (by omega)
  rw [show p.length-1+1 = p.length by omega, Walk.getVert_length] at hadj
  refine ⟨p.getVert (p.length-1),mem_evenVertices.mpr ?_,hadj.symm⟩
  rw [prefix_dist hp (by omega)]
  omega

private lemma common_neighbor_of_two_even [Fintype V] (hg : G.Connected) (r : V)
    (h : 2 ≤ (evenVertices G r).card) :
    ∃ z ∈ evenVertices G r, z ≠ r ∧ ∃ y, G.Adj r y ∧ G.Adj z y := by
  classical
  have hr : r ∈ evenVertices G r := by simp
  obtain ⟨v,hv,hne⟩ : ∃ v ∈ evenVertices G r, v ≠ r := by
    by_contra! hh
    have hsub : evenVertices G r ⊆ {r} := by
      intro x hx
      simp [hh x hx]
    have hc := Finset.card_le_card hsub
    simp at hc
    omega
  obtain ⟨p,_,hp⟩ := hg.exists_path_of_dist r v
  have hev := mem_evenVertices.mp hv
  have hpos := (hg r v).pos_dist_of_ne hne.symm
  have hlen : 2 ≤ p.length := by omega
  let z := p.getVert 2
  have hdist : G.dist r z = 2 := prefix_dist hp hlen
  have hzr : z ≠ r := by
    intro he
    simp [he] at hdist
  have ha := p.adj_getVert_succ (i := 0) (by omega)
  have hb := p.adj_getVert_succ (i := 1) (by omega)
  exact ⟨z,mem_evenVertices.mpr (by simp [hdist]),hzr,p.getVert 1,by simpa using ha,hb.symm⟩

/-- Any root gives a total dominating set of at most twice its even-distance count. -/
theorem root_even_witness [Fintype V] [Nontrivial V] (hg : G.Connected) (r : V) :
    ∃ D : Finset V, TotalDominates G D ∧ D.card ≤ 2 * (evenVertices G r).card := by
  classical
  choose f hf using hg.preconnected.exists_adj_of_nontrivial
  let C := evenVertices G r
  let D := C ∪ C.image f
  refine ⟨D,?_,?_⟩
  · intro x
    by_cases hx : x ∈ C
    · exact ⟨f x,Finset.mem_union_right _ (Finset.mem_image_of_mem f hx),hf x⟩
    · obtain ⟨y,hy,hxy⟩ := even_neighbor_of_notMem hg hx
      exact ⟨y,Finset.mem_union_left _ hy,hxy⟩
  · have h := Finset.card_union_le C (C.image f)
    have hi := Finset.card_image_le (s := C) (f := f)
    change D.card ≤ 2 * C.card
    dsimp only [D]
    omega

/-- If the even-distance side has more than one vertex, the first and third vertices
of a suitable geodesic can share their selected neighbor, saving one. -/
theorem root_even_witness_sharp [Fintype V] [Nontrivial V] (hg : G.Connected) (r : V)
    (h : 2 ≤ (evenVertices G r).card) :
    ∃ D : Finset V, TotalDominates G D ∧ D.card ≤ 2 * (evenVertices G r).card - 1 := by
  classical
  obtain ⟨z,hz,hzr,y,hry,hzy⟩ := common_neighbor_of_two_even hg r h
  choose f hf using hg.preconnected.exists_adj_of_nontrivial
  let C := evenVertices G r
  have hr : r ∈ C := by simp [C]
  let R := (C.erase r).erase z
  let D := C ∪ insert y (R.image f)
  refine ⟨D,?_,?_⟩
  · intro x
    by_cases hx : x ∈ C
    · by_cases he : x = r
      · subst x
        exact ⟨y,Finset.mem_union_right _ (Finset.mem_insert_self _ _),hry⟩
      · by_cases hze : x = z
        · subst x
          exact ⟨y,Finset.mem_union_right _ (Finset.mem_insert_self _ _),hzy⟩
        · have hR : x ∈ R := by simp [R,hze,he,hx]
          exact ⟨f x,Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f hR)),hf x⟩
    · obtain ⟨w,hw,hw'⟩ := even_neighbor_of_notMem hg hx
      exact ⟨w,Finset.mem_union_left _ hw,hw'⟩
  · have hc2 : 2 ≤ C.card := h
    have hcard := Finset.card_union_le C (insert y (R.image f))
    have hini := Finset.card_insert_le y (R.image f)
    have hi := Finset.card_image_le (s := R) (f := f)
    have hz' : z ∈ C.erase r := by simpa [C,hzr] using hz
    have hR : R.card = C.card - 2 := by
      simp [R,Finset.card_erase_of_mem hr,Finset.card_erase_of_mem hz']
      omega
    change D.card ≤ 2 * C.card - 1
    dsimp only [D]
    omega

section Minima
variable [Fintype V]

/-- The actual family of open-neighborhood total dominating finsets. -/
noncomputable def totalDomSets (G : SimpleGraph V) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter (TotalDominates G)

noncomputable def totalDominationNumber (G : SimpleGraph V) : ℕ :=
  if h : (totalDomSets G).Nonempty then (totalDomSets G).inf' h Finset.card else 0

lemma totalDominationNumber_le {D : Finset V} (hd : TotalDominates G D) :
    totalDominationNumber G ≤ D.card := by
  classical
  have hD : D ∈ totalDomSets G := by simp [totalDomSets,hd]
  have hn : (totalDomSets G).Nonempty := ⟨D,hD⟩
  rw [totalDominationNumber,dite_eq_left hn]
  exact Finset.inf'_le _ hD

/-- Minimum number of even-distance vertices among all choices of root. -/
noncomputable def minEven (G : SimpleGraph V) [Nonempty V] : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty (fun r => (evenVertices G r).card)

lemma exists_minEven [Nonempty V] : ∃ r, minEven G = (evenVertices G r).card := by
  obtain ⟨r,_,hr⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun r => (evenVertices G r).card)
  exact ⟨r,hr⟩

theorem total_le_twice_minEven [Nontrivial V] (hg : G.Connected) :
    totalDominationNumber G ≤ 2 * minEven G := by
  obtain ⟨r,hr⟩ := exists_minEven (G := G)
  obtain ⟨D,hD,hCard⟩ := root_even_witness hg r
  exact (totalDominationNumber_le hD).trans (hr ▸ hCard)

theorem total_le_twice_minEven_sub_one [Nontrivial V] (hg : G.Connected)
    (he : 2 ≤ minEven G) : totalDominationNumber G ≤ 2 * minEven G - 1 := by
  obtain ⟨r,hr⟩ := exists_minEven (G := G)
  obtain ⟨D,hD,hCard⟩ := root_even_witness_sharp hg r (hr ▸ he)
  exact (totalDominationNumber_le hD).trans (hr ▸ hCard)

end Minima

#print axioms root_even_witness
#print axioms root_even_witness_sharp
#print axioms total_le_twice_minEven
#print axioms total_le_twice_minEven_sub_one
end Graffiti302Even
