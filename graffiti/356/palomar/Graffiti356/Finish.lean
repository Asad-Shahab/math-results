module

public import Graffiti356.Graph
public import Graffiti356.Sums

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unnecessarySeqFocus false
namespace Graffiti356
open SimpleGraph Finset
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

noncomputable def trunk {a b : V} (p : G.Walk a b) : Finset V :=
  (range (p.length-1)).image (fun i => p.getVert (i+1))

lemma trunk_card {a b : V} {p : G.Walk a b} (hp : p.IsPath) :
    (trunk p).card = p.length-1 := by
  unfold trunk
  rw [card_image_of_injOn, card_range]
  intro i hi j hj e
  have hil := mem_range.mp (show i ∈ range (p.length-1) from hi)
  have hjl := mem_range.mp (show j ∈ range (p.length-1) from hj)
  have ee : i+1 = j+1 := hp.getVert_injOn (show i+1 ≤ p.length by omega)
    (show j+1 ≤ p.length by omega) e
  omega

lemma trunk_subset (t : G.IsTree) {a b : V} {p : G.Walk a b} (hp : p.IsPath) :
    trunk p ⊆ inside G := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
  have hi := mem_range.mp hi
  exact mem_filter.mpr ⟨mem_univ _, internal_nonleaf t hp (by omega) (by omega)⟩

lemma trunk_eq_support_on_inside {a b v : V} {p : G.Walk a b}
    (ha : G.degree a = 1) (hb : G.degree b = 1) (hv : v ∈ inside G) :
    v ∈ trunk p ↔ v ∈ p.support := by
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact p.getVert_mem_support _
  · intro h
    obtain ⟨i,rfl,hi⟩ := Walk.mem_support_iff_exists_getVert.mp h
    have hv := (mem_filter.mp hv).2
    have hz : i ≠ 0 := by
      rintro rfl
      rw [Walk.getVert_zero] at hv
      exact hv ha
    have hn : i ≠ p.length := by
      intro he
      rw [he, Walk.getVert_length] at hv
      exact hv hb
    exact mem_image.mpr ⟨i-1, mem_range.mpr (by omega), by congr 1 <;> omega⟩

lemma trunk_sum (t : G.IsTree) {a b : V} {p : G.Walk a b} (hp : p.IsPath)
    (ha : G.degree a = 1) (hb : G.degree b = 1) (hn : (leaves G).Nonempty) :
    (∑ v ∈ trunk p, leafDistance G hn v) ≤ tentSum p.length := by
  unfold trunk tentSum
  rw [sum_image]
  · apply sum_le_sum
    intro i hi
    have hil : i+1 ≤ p.length := by have := mem_range.mp hi; omega
    have hd := path_index_dist t hp hil
    apply le_min
    · have hh := leafDistance_le hn (x := p.getVert (i+1)) ha
      rwa [dist_comm, hd.1] at hh
    · exact (leafDistance_le hn hb).trans_eq hd.2
  · intro i hi j hj he
    have hil := mem_range.mp hi
    have hjl := mem_range.mp hj
    have ee : i+1 = j+1 := hp.getVert_injOn (show i+1 ≤ p.length by omega)
      (show j+1 ≤ p.length by omega) he
    omega

lemma fibre_bound (t : G.IsTree) {a b : V} {p : G.Walk a b} (hp : p.IsPath)
    (ha : G.degree a = 1) (hb : G.degree b = 1) (hn : (leaves G).Nonempty)
    (hmax : ∀ u w, G.dist u w ≤ p.length) (r : V ↪ ℕ) (l : V) :
    let W := (inside G \ trunk p).filter (fun v => firstLeaf t a r v = l)
    2 * (∑ v ∈ W, leafDistance G hn v) ≤ ((p.length+2)/2) * W.card := by
  classical
  let W := (inside G \ trunk p).filter (fun v => firstLeaf t a r v = l)
  change 2 * (∑ v ∈ W, leafDistance G hn v) ≤ ((p.length+2)/2) * W.card
  by_cases hne : W.Nonempty
  · have hW (v : V) (hv : v ∈ W) :
        v ∈ inside G ∧ v ∉ p.support ∧ firstLeaf t a r v = l := by
      obtain ⟨hh, ht⟩ := mem_filter.mp hv
      obtain ⟨hin, hout⟩ := mem_sdiff.mp hh
      exact ⟨hin, fun e => hout ((trunk_eq_support_on_inside ha hb hin).mpr e), ht⟩
    have hdesc (v : V) (hv : v ∈ W) : Desc t a v l := by
      have hh := hW v hv
      have hv' : v ≠ a := fun e => hh.2.1 (e.symm ▸ p.start_mem_support)
      simpa only [hh.2.2] using (firstLeaf_spec t r hv').1
    obtain ⟨w, hw, hmw⟩ := exists_max_image W (fun v => G.dist v l) hne
    let m := G.dist w l
    have hm := dist_off_bound t hp hmax (hW w hw).2.1 (hdesc w hw).2
    have hleaf : G.degree l = 1 := (hdesc w hw).1
    let q := route t a l
    have hq : q.IsPath := route_isPath t a l
    let g := fun v => G.dist v l - 1
    have hg : Set.InjOn g (W : Set V) := by
      intro v hv u hu he
      have hvl : v ≠ l := by intro e; exact (mem_filter.mp (hW v hv).1).2 (e.symm ▸ hleaf)
      have hul : u ≠ l := by intro e; exact (mem_filter.mp (hW u hu).1).2 (e.symm ▸ hleaf)
      have hvp := t.connected.pos_dist_of_ne hvl
      have hup := t.connected.pos_dist_of_ne hul
      obtain ⟨i,rfl,hi⟩ := Walk.mem_support_iff_exists_getVert.mp (hdesc v hv).2
      obtain ⟨j,rfl,hj⟩ := Walk.mem_support_iff_exists_getVert.mp (hdesc u hu).2
      change G.dist (q.getVert i) l - 1 = G.dist (q.getVert j) l - 1 at he
      rw [(path_index_dist t hq hi).2, (path_index_dist t hq hj).2] at he
      have e : i = j := by
        rw [(path_index_dist t hq hi).2] at hvp
        rw [(path_index_dist t hq hj).2] at hup
        omega
      rw [e]
    have ei : W.image g = range m := by
      ext j
      constructor
      · intro hj
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
        have hvl : v ≠ l := by intro e; exact (mem_filter.mp (hW v hv).1).2 (e.symm ▸ hleaf)
        have hvp := t.connected.pos_dist_of_ne hvl
        have hle := hmw v hv
        exact mem_range.mpr (show G.dist v l - 1 < m by dsimp [m]; omega)
      · intro hj
        have hjm := mem_range.mp hj
        obtain ⟨i,wi,hi⟩ := Walk.mem_support_iff_exists_getVert.mp (hdesc w hw).2
        have hm' : m = q.length-i := by
          dsimp [m]
          rw [← wi]
          exact (path_index_dist t hq hi).2
        let k := q.length-(j+1)
        have hik : i ≤ k := by dsimp [k]; omega
        have hkl : k < q.length := by dsimp [k]; omega
        have hip : 0 < i := by
          by_contra hn
          have hiz : i=0 := by omega
          rw [hiz, Walk.getVert_zero] at wi
          exact (hW w hw).2.1 (wi ▸ p.start_mem_support)
        have hka : q.getVert k ≠ a := by
          intro h
          have e := (hq.getVert_eq_start_iff (show k ≤ q.length by omega)).mp h
          omega
        have hanc : w ∈ (route t a (q.getVert k)).support := by
          rw [route_prefix t hq, ← wi]
          exact getVert_mem_prefix hik
        have hxout : q.getVert k ∉ p.support := by
          intro h
          exact (hW w hw).2.1 (by
            have hh := ancestor_trans t hanc (show q.getVert k ∈ (route t a b).support by rwa [route_eq t hp])
            rwa [route_eq t hp] at hh)
        have hxin : q.getVert k ∈ inside G := mem_filter.mpr
          ⟨mem_univ _, internal_nonleaf t hq (by omega) hkl⟩
        have hwa : w ≠ a := by
          intro e
          apply (hW w hw).2.1
          rw [e]
          exact p.start_mem_support
        have htag : firstLeaf t a r (q.getVert k) = l :=
          firstLeaf_propagates t r hwa
            hka hanc (q.getVert_mem_support k) (hW w hw).2.2
        have hx : q.getVert k ∈ W := mem_filter.mpr
          ⟨mem_sdiff.mpr ⟨hxin, fun hc => hxout ((trunk_eq_support_on_inside ha hb hxin).mp hc)⟩,htag⟩
        refine mem_image.mpr ⟨q.getVert k,hx,?_⟩
        change G.dist (q.getVert k) l - 1 = j
        rw [(path_index_dist t hq (show k ≤ q.length by omega)).2]
        dsimp [k]
        omega
    have hcard : W.card = m := by rw [← card_image_of_injOn hg, ei, card_range]
    have hsum : (∑ v ∈ W, leafDistance G hn v) ≤ ∑ j ∈ range m, (j+1) := by
      rw [← ei, sum_image hg]
      apply sum_le_sum
      intro v hv
      have hvl : v ≠ l := by intro e; exact (mem_filter.mp (hW v hv).1).2 (e.symm ▸ hleaf)
      have hvp := t.connected.pos_dist_of_ne hvl
      have h := leafDistance_le hn (x := v) hleaf
      change leafDistance G hn v ≤ G.dist v l - 1 + 1
      omega
    have hex : m + 1 ≤ (p.length+2)/2 := by dsimp [m]; omega
    calc
      _ ≤ 2 * (∑ j ∈ range m, (j+1)) := Nat.mul_le_mul_left _ hsum
      _ = m * (m+1) := triangular m
      _ ≤ ((p.length+2)/2) * W.card := by
        rw [hcard, Nat.mul_comm ((p.length+2)/2) m]
        exact Nat.mul_le_mul_left _ hex
  · simp [not_nonempty_iff_eq_empty.mp hne]


def TotallyDominates (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v, ∃ u ∈ S, G.Adj v u

lemma exists_leaf (t : G.IsTree) (hn : 2 < Fintype.card V) : (leaves G).Nonempty := by
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v, hv⟩ := t.exists_vert_degree_one_of_nontrivial
  exact ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩⟩

/-- The factor 2 bound, expressed without division. -/
theorem twice_mean_nearest_leaf (t : G.IsTree) (hV : 2 < Fintype.card V)
    (hn : (leaves G).Nonempty) (D : Finset V) (hD : TotallyDominates G D) :
    2 * (∑ v ∈ inside G, leafDistance G hn v) ≤ D.card * (inside G).card ∧
    (centers G).card ≤ 2 ∧ (inside G).Nonempty := by
  classical
  haveI : Nonempty V := t.connected.nonempty
  have he := (connected_iff_ediam_ne_top (G := G)).mp t.connected
  obtain ⟨a,b,hab⟩ := exists_dist_eq_diam (G := G)
  obtain ⟨p,hp,hlen⟩ := t.connected.exists_path_of_dist a b
  have hmax (u w : V) : G.dist u w ≤ p.length := by
    rw [hlen, hab]
    exact dist_le_diam he
  have hd := diameter_ge_two t hp hmax hV
  have hpos : 0 < p.length := by omega
  have hb := diameter_endpoint_leaf t hp hpos hmax
  have ha := diameter_endpoint_leaf t hp.reverse (by simpa) (by simpa)
  let ρ : V ↪ ℕ := (Fintype.equivFin V).toEmbedding.trans ⟨Fin.val, Fin.val_injective⟩
  have hB := bound_by_partition (inside G) (trunk p) p.length hd (trunk_subset t hp)
    (leafDistance G hn) (trunk_card hp) (trunk_sum t hp ha hb hn)
    (firstLeaf t a ρ) (fibre_bound t hp ha hb hn hmax ρ)
  have hdom := dominating_ge_path t hp D hD
  have hbound : (p.length+2)/2 ≤ D.card := by omega
  refine ⟨hB.trans (Nat.mul_le_mul_right _ hbound), centers_le_two t hp hmax, ?_⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (trunk p).card by rw [trunk_card hp]; omega)
  exact ⟨x, trunk_subset t hp hx⟩

noncomputable def totalDominators (G : SimpleGraph V) : Finset (Finset V) := by
  classical
  exact Finset.univ.powerset.filter (TotallyDominates G)

lemma totalDominators_nonempty (t : G.IsTree) (hn : 2 < Fintype.card V) :
    (totalDominators G).Nonempty := by
  classical
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine ⟨Finset.univ, mem_filter.mpr ⟨by simp, ?_⟩⟩
  intro v
  obtain ⟨u, h⟩ := t.connected.preconnected.exists_adj_of_nontrivial v
  exact ⟨u, mem_univ _, h⟩

noncomputable def totalDominationNumber (G : SimpleGraph V)
    (h : (totalDominators G).Nonempty) : ℕ :=
  (totalDominators G).inf' h Finset.card

/-- Original Conjecture 356, after multiplying the positive denominator out.
The sum is over exactly the vertices with positive distance to the leaf set. -/
theorem conjecture356 (t : G.IsTree) (hn : 2 < Fintype.card V) :
    (centers G).card * (∑ v ∈ inside G, leafDistance G (exists_leaf t hn) v) ≤
      totalDominationNumber G (totalDominators_nonempty t hn) * (inside G).card := by
  classical
  let C := ∑ v ∈ inside G, leafDistance G (exists_leaf t hn) v
  unfold totalDominationNumber
  obtain ⟨D, hD, hmin⟩ := exists_min_image (totalDominators G) Finset.card
    (totalDominators_nonempty t hn)
  have hD' : TotallyDominates G D := (mem_filter.mp hD).2
  have hh := twice_mean_nearest_leaf t hn (exists_leaf t hn) D hD'
  have eq : (totalDominators G).inf' (totalDominators_nonempty t hn) Finset.card = D.card :=
    le_antisymm (inf'_le _ hD) (le_inf' _ _ hmin)
  rw [eq]
  exact (Nat.mul_le_mul_right C hh.2.1).trans hh.1

#print axioms conjecture356
#print axioms twice_mean_nearest_leaf

end Graffiti356
