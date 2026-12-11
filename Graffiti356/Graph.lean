module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Graffiti356
open SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

lemma path_length (t : G.IsTree) {a b : V} {p : G.Walk a b} (hp : p.IsPath) :
    p.length = G.dist a b := by
  obtain ⟨q, hq, hlen⟩ := t.connected.exists_path_of_dist a b
  have e := (t.isAcyclic.subsingleton_path a b).elim (⟨p, hp⟩ : G.Path a b) ⟨q, hq⟩
  exact (congrArg (fun s : G.Path a b => s.val.length) e).trans hlen

lemma path_index_dist (t : G.IsTree) {a b : V} {p : G.Walk a b} (hp : p.IsPath)
    {i : ℕ} (hi : i ≤ p.length) :
    G.dist a (p.getVert i) = i ∧ G.dist (p.getVert i) b = p.length - i := by
  constructor
  · rw [← path_length t (hp.take i), p.take_length, min_eq_left hi]
  · rw [← path_length t (hp.drop i), p.drop_length]

lemma append_path {a b c : V} {p : G.Walk a b} {q : G.Walk b c}
    (hp : p.IsPath) (hq : q.IsPath)
    (h : ∀ x ∈ p.support, ∀ y ∈ q.support, y ≠ b → x ≠ y) :
    (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
  refine ⟨hp.support_nodup, hq.support_nodup.tail, ?_⟩
  intro x hx y hy
  rintro rfl
  have hxq' := List.mem_of_mem_tail hy
  have hb : x ≠ b := by
    rintro rfl
    have hn := hq.support_nodup
    rw [← q.cons_tail_support] at hn
    exact (List.nodup_cons.mp hn).1 hy
  exact h x hx x hxq' hb rfl

lemma dominating_ge_path (t : G.IsTree) {a b : V} {p : G.Walk a b} (hp : p.IsPath)
    (s : Finset V) (hs : ∀ v : V, ∃ w ∈ s, G.Adj v w) :
    p.length + 1 ≤ 2 * s.card := by
  classical
  let U := p.support.toFinset
  have hU : U.card = p.length + 1 := by
    rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support]
  let f : V → V := fun v => (hs v).choose
  have hf (v : V) : f v ∈ s ∧ G.Adj v (f v) := (hs v).choose_spec
  have bound (w : V) : (U.filter (fun v => f v = w)).card ≤ 2 := by
    have hb := fun {v : V} (hv : v ∈ U.filter (fun v => f v = w)) =>
      (Finset.mem_filter.mp hv).2 ▸ (hf v).2
    let T := U.filter (fun v => f v = w)
    let g : V → ℕ := fun v => G.dist a v
    have hi : Set.InjOn g (T : Set V) := by
      intro x hx y hy e
      obtain ⟨i, rfl, hil⟩ := Walk.mem_support_iff_exists_getVert.mp
        (List.mem_toFinset.mp (Finset.mem_filter.mp (show x ∈ T from hx)).1)
      obtain ⟨j, rfl, hjl⟩ := Walk.mem_support_iff_exists_getVert.mp
        (List.mem_toFinset.mp (Finset.mem_filter.mp (show y ∈ T from hy)).1)
      change G.dist a (p.getVert i) = G.dist a (p.getVert j) at e
      rw [(path_index_dist t hp hil).1, (path_index_dist t hp hjl).1] at e
      rw [e]
    rw [← Finset.card_image_of_injOn hi]
    calc
      (T.image g).card ≤ ({G.dist a w - 1, G.dist a w + 1} : Finset ℕ).card := by
        apply Finset.card_le_card
        intro j hj
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj
        have h := t.dist_eq_dist_add_one_of_adj a (hb hv)
        simp only [Finset.mem_insert, Finset.mem_singleton, g]
        omega
      _ ≤ 2 := by
        exact Finset.card_insert_le _ _
  rw [← hU]
  calc
    U.card = ∑ w ∈ s, (U.filter (fun v => f v = w)).card := by
      simpa only [Finset.card_eq_sum_ones] using
        (Finset.sum_fiberwise_of_maps_to (g := f) (s := U) (t := s)
          (fun v _ => (hf v).1) (fun _ => (1 : ℕ))).symm
    _ ≤ ∑ _w ∈ s, 2 := Finset.sum_le_sum fun w _ => bound w
    _ = 2 * s.card := by simp [Nat.mul_comm]

lemma shared_prefix (t : G.IsTree) {a b c : V} {p : G.Walk a b} {q : G.Walk a c}
    (hp : p.IsPath) (hq : q.IsPath) {i : ℕ} (hi : i ≤ p.length)
    (hj : i ≤ q.length) (e : p.getVert i = q.getVert i) {j : ℕ} (hji : j ≤ i) :
    p.getVert j = q.getVert j := by
  have e' := (t.isAcyclic.subsingleton_path a (q.getVert i)).elim
    (⟨(p.take i).copy rfl e, (Walk.isPath_copy _ _ _).mpr (hp.take i)⟩ : G.Path a (q.getVert i))
    ⟨q.take i, hq.take i⟩
  have hh := congrArg (fun z : G.Path a (q.getVert i) => z.val.getVert j) e'
  simpa [Walk.take_getVert, min_eq_right hji] using hh

structure Fork {a b : V} (p : G.Walk a b) (x : V) where
  i : ℕ
  index_le : i ≤ p.length
  branch : G.Walk (p.getVert i) x
  branch_path : branch.IsPath
  meet : ∀ v ∈ branch.support, v ∈ p.support → v = p.getVert i

noncomputable def fork (t : G.IsTree) {a b : V} {p : G.Walk a b} (hp : p.IsPath)
    (x : V) : Fork p x := by
  classical
  let q := (t.connected.exists_path_of_dist a x).choose
  have hq := (t.connected.exists_path_of_dist a x).choose_spec.1
  let I := (Finset.range (min p.length q.length + 1)).filter
    (fun i => p.getVert i = q.getVert i)
  have hne : I.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), ?_⟩⟩
    simp [Walk.getVert_zero]
  let i := I.max' hne
  have hi := Finset.mem_filter.mp (Finset.max'_mem I hne)
  have il : i ≤ p.length := by have := Finset.mem_range.mp hi.1; omega
  have jl : i ≤ q.length := by have := Finset.mem_range.mp hi.1; omega
  change i ∈ _ ∧ p.getVert i = q.getVert i at hi
  refine ⟨i, il, (q.drop i).copy hi.2.symm rfl,
    (Walk.isPath_copy _ _ _).mpr (hq.drop i), ?_⟩
  intro v hv h'
  rw [Walk.support_copy] at hv
  obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hv
  rw [Walk.drop_getVert] at h' ⊢
  obtain ⟨j, ej, hj⟩ := Walk.mem_support_iff_exists_getVert.mp h'
  have hik : i+k ≤ q.length := by
    rw [Walk.drop_length] at hk
    omega
  have e' : j = i+k := by
    have e := congrArg (G.dist a) ej
    rwa [(path_index_dist t (hq : q.IsPath) hik).1, (path_index_dist t hp hj).1] at e
  have hmem : i+k ∈ I := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
    · omega
    · simpa [e'] using ej
  have hmax : i+k ≤ i := Finset.le_max' I _ hmem
  have hkz : k = 0 := by omega
  simp [hkz, hi.2]

lemma Fork.dist_left (t : G.IsTree) {a b x : V} {p : G.Walk a b} (hp : p.IsPath)
    (f : Fork p x) : G.dist a x = f.i + f.branch.length := by
  have ep := append_path (hp.take f.i) f.branch_path
    (fun v hv w hw hne e => hne (f.meet w hw (e ▸ (Walk.isSubwalk_take p f.i).support_subset hv)))
  rw [← path_length t ep, Walk.length_append, Walk.take_length, min_eq_left f.index_le]

lemma Fork.dist_right (t : G.IsTree) {a b x : V} {p : G.Walk a b} (hp : p.IsPath)
    (f : Fork p x) : G.dist b x = p.length - f.i + f.branch.length := by
  have ep := append_path (hp.drop f.i).reverse f.branch_path (by
    intro v hv w hw hne e
    apply hne (f.meet w hw _)
    rw [← e]
    simpa only [Walk.support_reverse, List.mem_reverse] using
      (show v ∈ (p.drop f.i).support from by simpa using hv) |> (Walk.isSubwalk_drop p f.i).support_subset)
  rw [← path_length t ep, Walk.length_append, Walk.length_reverse, Walk.drop_length]

lemma Fork.length_le_half {a b x : V} {p : G.Walk a b} (hp : p.IsPath)
    (f : Fork p x) (t : G.IsTree) (hmax : ∀ u v, G.dist u v ≤ p.length) :
    f.branch.length ≤ p.length / 2 := by
  have h1 := hmax a x
  have h2 := hmax b x
  rw [f.dist_left t hp] at h1
  rw [f.dist_right t hp] at h2
  have := f.index_le
  omega


noncomputable def route (t : G.IsTree) (a x : V) : G.Walk a x :=
  (t.connected.exists_path_of_dist a x).choose

lemma route_isPath (t : G.IsTree) (a x : V) : (route t a x).IsPath :=
  (t.connected.exists_path_of_dist a x).choose_spec.1

lemma route_eq (t : G.IsTree) {a x : V} {p : G.Walk a x} (hp : p.IsPath) :
    route t a x = p :=
  congrArg Subtype.val ((t.isAcyclic.subsingleton_path a x).elim
    (⟨route t a x, route_isPath t a x⟩ : G.Path a x) ⟨p, hp⟩)

lemma route_prefix (t : G.IsTree) {a x : V} {p : G.Walk a x} (hp : p.IsPath) (i : ℕ) :
    route t a (p.getVert i) = p.take i := route_eq t (hp.take i)

lemma ancestor_trans (t : G.IsTree) {a v w x : V} (hv : v ∈ (route t a w).support)
    (hw : w ∈ (route t a x).support) : v ∈ (route t a x).support := by
  obtain ⟨i, hi, _⟩ := Walk.mem_support_iff_exists_getVert.mp hw
  subst w
  rw [route_prefix t (route_isPath t a x)] at hv
  exact (Walk.isSubwalk_take _ _).support_subset hv

lemma internal_nonleaf (t : G.IsTree) {a b : V} {p : G.Walk a b} (hp : p.IsPath)
    {i : ℕ} (hi : 0 < i) (hj : i < p.length) :
    G.degree (p.getVert i) ≠ 1 := by
  intro h
  obtain ⟨w, _, hw⟩ := degree_eq_one_iff_existsUnique_adj.mp h
  have h₁ := (p.adj_getVert_succ (i := i-1) (by omega)).symm
  have e : i-1+1=i := by omega
  rw [e] at h₁
  have h₂ := p.adj_getVert_succ hj
  have he := (hw _ h₁).trans (hw _ h₂).symm
  have ee : i-1 = i+1 := hp.getVert_injOn (show i-1 ≤ p.length by omega)
    (show i+1 ≤ p.length by omega) he
  omega

lemma shallow_neighbor (t : G.IsTree) {a x y : V} (h : G.Adj x y)
    (h' : G.dist a y < G.dist a x) :
    y = (route t a x).penultimate := by
  have hh : y ∈ (route t a x).support := by
    by_contra hn
    have hp := (route_isPath t a x).concat hn h
    have e := path_length t hp
    rw [Walk.length_concat, path_length t (route_isPath t a x)] at e
    omega
  exact t.isAcyclic.eq_penultimate_of_adj_end (route_isPath t a x) h hh

lemma deep_neighbor_ancestor (t : G.IsTree) {a x y : V} (h : G.Adj x y)
    (h' : G.dist a x < G.dist a y) :
    x ∈ (route t a y).support := by
  have hh : y ∉ (route t a x).support := by
    intro hy
    obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hy
    rw [(path_index_dist t (route_isPath t a x) hi).1,
      ← path_length t (route_isPath t a x)] at h'
    omega
  rw [route_eq t ((route_isPath t a x).concat hh h)]
  exact Walk.support_subset_support_concat _ _ (Walk.end_mem_support _)

lemma exists_desc_leaf (t : G.IsTree) {a v : V} (hne : v ≠ a) :
    ∃ x, G.degree x = 1 ∧ v ∈ (route t a x).support := by
  classical
  let s : Finset V := Finset.univ.filter (fun x => v ∈ (route t a x).support)
  have hneS : s.Nonempty := ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Walk.end_mem_support _⟩⟩
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image s (G.dist a) hneS
  have hxa : x ≠ a := by
    rintro rfl
    have hv := (Finset.mem_filter.mp hx).2
    rw [route_eq t (show (Walk.nil : G.Walk x x).IsPath by simp)] at hv
    exact hne (by simpa using hv)
  refine ⟨x, ?_, (Finset.mem_filter.mp hx).2⟩
  apply degree_eq_one_iff_existsUnique_adj.mpr
  have hnil : ¬(route t a x).Nil := fun hh => hxa hh.eq.symm
  refine ⟨(route t a x).penultimate, (route t a x).adj_penultimate hnil |>.symm, ?_⟩
  intro y hy
  have h' := t.dist_eq_dist_add_one_of_adj a hy
  rcases h' with h' | h'
  · exact shallow_neighbor t (a := a) hy (by omega)
  · have hh := deep_neighbor_ancestor t (a := a) hy (by omega)
    have hmem : y ∈ s := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ancestor_trans t (Finset.mem_filter.mp hx).2 hh⟩
    have := hmax y hmem
    omega

lemma Fork.path_eq (t : G.IsTree) {a b x : V} {p : G.Walk a b} (hp : p.IsPath)
    (f : Fork p x) : route t a x = (p.take f.i).append f.branch :=
  route_eq t (append_path (hp.take f.i) f.branch_path
    (fun v hv w hw hne e => hne (f.meet w hw (e ▸ (Walk.isSubwalk_take p f.i).support_subset hv))))

lemma path_dist_of_le (t : G.IsTree) {a b : V} {p : G.Walk a b} (hp : p.IsPath)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    G.dist (p.getVert i) (p.getVert j) = j-i := by
  have eq : (p.drop i).getVert (j-i) = p.getVert j := by
    rw [Walk.drop_getVert, Nat.add_sub_of_le hij]
  have hle : j-i ≤ (p.drop i).length := by rw [Walk.drop_length]; omega
  have h := (path_index_dist t (hp.drop i) hle).1
  rwa [eq] at h

lemma diameter_endpoint_leaf (t : G.IsTree) {a b : V} {p : G.Walk a b} (hp : p.IsPath)
    (hpos : 0 < p.length) (hmax : ∀ u v, G.dist u v ≤ p.length) : G.degree b = 1 := by
  apply degree_eq_one_iff_existsUnique_adj.mpr
  have hnil : ¬p.Nil := fun h => by have := h.length_eq_zero; omega
  have hroute := route_eq t hp
  refine ⟨p.penultimate, (p.adj_penultimate hnil).symm, ?_⟩
  intro y hy
  have hle := hmax a y
  have hne := t.dist_ne_of_adj a hy
  have hlen := path_length t hp
  rw [← hroute]
  exact shallow_neighbor t (a := a) hy (by omega)

lemma diameter_ge_two (t : G.IsTree) {a b : V} {p : G.Walk a b} (hp : p.IsPath)
    (hmax : ∀ u v, G.dist u v ≤ p.length) (hn : 2 < Fintype.card V) : 2 ≤ p.length := by
  by_contra h
  have hsub : (Finset.univ : Finset V) ⊆ ({a,b} : Finset V) := by
    intro v _
    let f := fork t hp v
    have hlen := f.length_le_half hp t hmax
    have hzero : f.branch.length = 0 := by omega
    have he := Walk.eq_of_length_eq_zero hzero
    have hie : f.i ≤ p.length := f.index_le
    have hv : f.i = 0 ∨ f.i = p.length := by omega
    rw [← he]
    rcases hv with e | e <;> simp [e, Walk.getVert_zero, Walk.getVert_length]
  have hle := Finset.card_le_card hsub
  have hc : ({a,b} : Finset V).card ≤ 2 := Finset.card_le_two
  rw [Finset.card_univ] at hle
  omega

noncomputable def centers (G : SimpleGraph V) : Finset V :=
  (Set.toFinite G.center).toFinset

lemma centers_le_two (t : G.IsTree) {a b : V} {p : G.Walk a b} (hp : p.IsPath)
    (hmax : ∀ u v, G.dist u v ≤ p.length) : (centers G).card ≤ 2 := by
  classical
  let m := p.length / 2
  let r := (p.length+1)/2
  have hm : m ≤ p.length := by dsimp [m]; omega
  have hr : G.eccent (p.getVert m) ≤ (r : ENat) := by
    apply (eccent_le_iff _ _).mpr
    intro x
    let f := fork t hp x
    have h₁ := hmax a x
    have h₂ := hmax b x
    rw [f.dist_left t hp] at h₁
    rw [f.dist_right t hp] at h₂
    have hli := f.index_le
    have ht := t.connected.dist_triangle (u := p.getVert m) (v := p.getVert f.i) (w := x)
    rw [← path_length t f.branch_path] at ht
    rw [← (t.connected _ _).coe_dist_eq_edist, ENat.natCast_le_natCast]
    by_cases hi : m ≤ f.i
    · rw [path_dist_of_le t hp hi hli] at ht
      dsimp [r, m] at *
      omega
    · rw [dist_comm (u := p.getVert m) (v := p.getVert f.i), path_dist_of_le t hp (by omega : f.i ≤ m) hm] at ht
      dsimp [r, m] at *
      omega
  have hsub : centers G ⊆ ({p.getVert m, p.getVert r} : Finset V) := by
    intro x hx
    have he : G.eccent x = G.radius := (mem_center_iff x).mp
      (by simpa [centers] using hx)
    have ex : G.eccent x ≤ (r : ENat) := by
      rw [he]
      exact radius_le_eccent.trans hr
    let f := fork t hp x
    have hli := f.index_le
    have h₁ := (eccent_le_iff x _).mp ex a
    have h₂ := (eccent_le_iff x _).mp ex b
    rw [edist_comm, ← (t.connected _ _).coe_dist_eq_edist, ENat.natCast_le_natCast,
      f.dist_left t hp] at h₁
    rw [edist_comm, ← (t.connected _ _).coe_dist_eq_edist, ENat.natCast_le_natCast,
      f.dist_right t hp] at h₂
    have hz : f.branch.length = 0 := by dsimp [r] at *; omega
    have hix : f.i = m ∨ f.i = r := by dsimp [m,r] at *; omega
    rw [← Walk.eq_of_length_eq_zero hz]
    rcases hix with e | e <;> simp [e]
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

lemma getVert_mem_prefix {a b : V} {p : G.Walk a b} {i j : ℕ} (h : i ≤ j) :
    p.getVert i ∈ (p.take j).support := by
  simpa only [Walk.take_getVert, min_eq_right h] using (p.take j).getVert_mem_support i

def leaves (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter (fun v => G.degree v = 1)

def inside (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter (fun v => G.degree v ≠ 1)

noncomputable def leafDistance (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : (leaves G).Nonempty) (v : V) : ℕ := (leaves G).inf' hn (G.dist v)

lemma leafDistance_le (hn : (leaves G).Nonempty) {x l : V} (hl : G.degree l = 1) :
    leafDistance G hn x ≤ G.dist x l :=
  Finset.inf'_le (G.dist x) (show l ∈ leaves G from Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩)

def Desc (t : G.IsTree) (a v x : V) : Prop :=
  G.degree x = 1 ∧ v ∈ (route t a x).support

lemma exists_firstLeaf (t : G.IsTree) {a v : V} (r : V ↪ ℕ) (hv : v ≠ a) :
    ∃ x, Desc t a v x ∧ ∀ w, Desc t a v w → r x ≤ r w := by
  classical
  let S := Finset.univ.filter (Desc t a v)
  have hS : S.Nonempty := by
    obtain ⟨x,hx⟩ := exists_desc_leaf t hv
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  obtain ⟨x,hx,hmin⟩ := Finset.exists_min_image S r hS
  exact ⟨x, (Finset.mem_filter.mp hx).2,
    fun w h => hmin w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩

noncomputable def firstLeaf (t : G.IsTree) (a : V) (r : V ↪ ℕ) (v : V) : V :=
  if h : v = a then a else (exists_firstLeaf t r h).choose

lemma firstLeaf_spec (t : G.IsTree) {a v : V} (r : V ↪ ℕ) (hv : v ≠ a) :
    Desc t a v (firstLeaf t a r v) ∧
      ∀ w, Desc t a v w → r (firstLeaf t a r v) ≤ r w := by
  unfold firstLeaf
  rw [dite_eq_right hv]
  exact (exists_firstLeaf t r hv).choose_spec

lemma firstLeaf_propagates (t : G.IsTree) {a v w l : V} (r : V ↪ ℕ)
    (hv : v ≠ a) (hw : w ≠ a) (h₁ : v ∈ (route t a w).support)
    (h₂ : w ∈ (route t a l).support) (hl : firstLeaf t a r v = l) :
    firstLeaf t a r w = l := by
  have hv' := firstLeaf_spec t r hv
  have hw' := firstLeaf_spec t r hw
  rw [hl] at hv'
  apply r.injective
  exact le_antisymm (hw'.2 l ⟨hv'.1.1,h₂⟩)
    (hv'.2 _ ⟨hw'.1.1,ancestor_trans t h₁ hw'.1.2⟩)

lemma off_path_index (t : G.IsTree) {a b l : V} {p : G.Walk a b} (hp : p.IsPath)
    {i : ℕ} (h : (route t a l).getVert i ∉ p.support) (f : Fork p l) : f.i < i := by
  by_contra hni
  have hi : i ≤ f.i := by omega
  apply h
  rw [f.path_eq t hp, Walk.getVert_append']
  have hl : (p.take f.i).length = f.i := by rw [Walk.take_length, min_eq_left f.index_le]
  rw [hl, ite_eq_left hi, Walk.take_getVert, min_eq_right hi]
  exact p.getVert_mem_support _

lemma dist_off_bound (t : G.IsTree) {a b l v : V} {p : G.Walk a b} (hp : p.IsPath)
    (hmax : ∀ u w, G.dist u w ≤ p.length) (hv : v ∉ p.support)
    (hl : v ∈ (route t a l).support) : G.dist v l + 1 ≤ p.length / 2 := by
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hl
  let f := fork t hp l
  have hib := off_path_index t hp hv f
  have hl := f.length_le_half hp t hmax
  have hlen := congrArg Walk.length (f.path_eq t hp)
  rw [Walk.length_append, Walk.take_length, min_eq_left f.index_le] at hlen
  rw [(path_index_dist t (route_isPath t a l) hi).2]
  omega

/-- The minimum distance is positive precisely at the nonleaves. -/
lemma leafDistance_pos_iff (t : G.IsTree) (hn : (leaves G).Nonempty) (v : V) :
    0 < leafDistance G hn v ↔ G.degree v ≠ 1 := by
  constructor
  · intro h h'
    have hz := leafDistance_le hn (x := v) h'
    rw [dist_self] at hz
    omega
  · intro h
    unfold leafDistance
    change 1 ≤ (leaves G).inf' hn (G.dist v)
    apply Finset.le_inf'
    intro l hl
    have hleaf := (Finset.mem_filter.mp hl).2
    exact t.connected.pos_dist_of_ne (fun e => h (by rw [e]; exact hleaf))

end Graffiti356
