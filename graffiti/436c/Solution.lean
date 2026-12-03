import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

set_option linter.unusedSectionVars false

namespace WOW436c
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def deg (S : Finset V) (v : V) : ℕ := (S.filter (G.Adj v)).card
def leaves (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  univ.filter (fun v => deg G univ v = 1)
def Dominator (v : V) : Prop :=
  ∃ u, u ≠ v ∧ ∀ z, z = u ∨ G.Adj u z → z = v ∨ G.Adj v z
def Admissible (k : ℕ) : Prop :=
  k ≤ (univ.filter (fun v => deg G univ v ≤ Fintype.card V-k)).card

lemma degree_parts (S : Finset V) (v : V) :
    deg G univ v = deg G S v + deg G (univ \ S) v := by
  classical
  unfold deg
  rw [← card_union_of_disjoint]
  · congr 1
    ext a
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_sdiff]
    tauto
  · exact Finset.disjoint_left.mpr fun a ha hb =>
      (mem_sdiff.mp (mem_filter.mp hb).1).2 (mem_filter.mp ha).1

lemma deg_le_card (S : Finset V) (v : V) : deg G S v ≤ S.card :=
  card_filter_le _ _

lemma adj_of_deg_eq_card {S : Finset V} {v z : V} (h : deg G S v = S.card)
    (hz : z ∈ S) : G.Adj v z := by
  have e : S.filter (G.Adj v) = S :=
    eq_of_subset_of_card_le (filter_subset _ _) (by simpa [deg] using h.ge)
  have : z ∈ S.filter (G.Adj v) := e.symm ▸ hz
  exact (mem_filter.mp this).2

lemma adj_of_deg_one {S : Finset V} {v : V} (h : deg G S v = 1) :
    ∃ u ∈ S, G.Adj v u ∧ ∀ z ∈ S, G.Adj v z → z = u := by
  obtain ⟨u,hu⟩ := card_eq_one.mp h
  have hum : u ∈ S.filter (G.Adj v) := by rw [hu]; simp
  exact ⟨u,(mem_filter.mp hum).1,(mem_filter.mp hum).2,
    fun z hz hvz => by
      have hm := mem_filter.mpr ⟨hz,hvz⟩
      rw [hu] at hm
      exact mem_singleton.mp hm⟩

lemma saturated {S : Finset V} {v : V}
    (hS : ∀ x ∈ S, deg G S x ≤ 1)
    (hv : v ∈ S) (ht : deg G univ v = (univ \ S).card+1) :
    Dominator G v ∧ ∀ z ∉ S, G.Adj v z := by
  have he := degree_parts G S v
  have hs := hS v hv
  have hc := deg_le_card G (univ \ S) v
  have h1 : deg G S v = 1 := by omega
  have hall : ∀ z ∉ S, G.Adj v z := fun z hz =>
    adj_of_deg_eq_card G (by omega) (mem_sdiff.mpr ⟨mem_univ z, hz⟩)
  refine ⟨?_,hall⟩
  obtain ⟨u,hu,huv,_⟩ := adj_of_deg_one G h1
  refine ⟨u,huv.ne.symm,?_⟩
  intro z hz
  rcases hz with rfl | huz
  · exact Or.inr huv
  by_cases hzS : z ∈ S
  · left
    have hh : 1 ≤ deg G S u := card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,huv.symm⟩⟩
    obtain ⟨w,_,_,hw⟩ := adj_of_deg_one G (by have := hS u hu; omega : deg G S u = 1)
    exact (hw z hzS huz).trans (hw v hv huv.symm).symm
  · exact Or.inr (hall z hzS)


lemma deg_le_of_nonadj {S : Finset V} {v z : V} (hz : z ∈ S)
    (h : ¬ G.Adj v z) : deg G S v + 1 ≤ S.card := by
  apply Nat.succ_le_of_lt
  exact lt_of_le_of_ne (deg_le_card G S v)
    (fun e => h (adj_of_deg_eq_card G e hz))

lemma admit_of_subset {S : Finset V} {r : ℕ} (h : r ≤ S.card)
    (hx : ∀ v ∈ S, deg G univ v ≤ Fintype.card V-r) : Admissible G r := by
  exact h.trans (card_le_card (fun v hv => mem_filter.mpr ⟨mem_univ v, hx v hv⟩))

lemma t_card (S : Finset V) : (univ \ S).card = Fintype.card V-S.card := by
  rw [card_sdiff_of_subset (subset_univ S), card_univ]

lemma admissible_two {l v : V} (hn : 3 < Fintype.card V)
    (hl : deg G univ l = 1) (hlv : G.Adj l v)
    (hx : ∀ z, G.Adj l z → z = v) : Admissible G 2 := by
  have hcard : ({l,v} : Finset V).card = 2 := by simp [hlv.ne]
  have hre : ({l,v} : Finset V) ≠ univ := by
    intro h
    rw [h,card_univ] at hcard
    omega
  have hne : (univ \ ({l,v} : Finset V)).Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro h
    exact hre (eq_of_subset_of_card_le (subset_univ _) (by
      have he := t_card ({l,v} : Finset V)
      rw [h,card_empty,hcard] at he
      rw [card_univ,hcard]
      omega))
  obtain ⟨w,hw⟩ := hne
  have hwl : w ≠ l := by simpa using fun e => (mem_sdiff.mp hw).2 (by simp [e])
  have hwv : w ≠ v := by simpa using fun e => (mem_sdiff.mp hw).2 (by simp [e])
  refine admit_of_subset G (S := {l,w}) (by simp [hwl.symm]) ?_
  intro z hz
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with rfl | he
  · omega
  · subst z
    have hc : deg G univ w + 1 ≤ (univ.erase w : Finset V).card := by
      apply le_trans _ (deg_le_of_nonadj G (S := univ.erase w) (v := w) (z := l)
        (by simp [hwl.symm]) (fun h => hwv (hx w h.symm)))
      have eqd : deg G univ w = deg G (univ.erase w) w := by
        unfold deg
        congr 1
        ext x
        simp only [mem_filter,mem_univ,true_and,mem_erase]
        exact ⟨fun h => ⟨⟨h.ne.symm,trivial⟩,h⟩,And.right⟩
      rw [eqd]
    rw [card_erase_of_mem (mem_univ w),card_univ] at hc
    omega

lemma all_saturates_have_same_neighbor {S : Finset V}
    (hS : ∀ x ∈ S, deg G S x ≤ 1)
    {v l : V} (hv : v ∈ S) (ht : deg G univ v = (univ \ S).card+1)
    (hl : l ∉ S) (hl1 : deg G univ l = 1) :
    ∀ x ∈ S, deg G univ x = (univ \ S).card+1 → x = v := by
  obtain ⟨u,_,_,hu⟩ := adj_of_deg_one G hl1
  intro x hx hsat
  have he := hu x (mem_univ _) ((saturated G hS hx hsat).2 l hl).symm
  have hvu := hu v (mem_univ _) ((saturated G hS hv ht).2 l hl).symm
  exact he.trans hvu.symm

lemma has_leaf_neighbor_of_large {w : V}
    (hw : (univ \ leaves G).card ≤ deg G univ w) (hW : w ∉ leaves G) :
    ∃ l ∈ leaves G, G.Adj w l := by
  classical
  by_contra! h
  have hsub : univ.filter (G.Adj w) ⊆ (univ \ leaves G).erase w := by
    intro l hl
    have hwl := (mem_filter.mp hl).2
    exact mem_erase.mpr ⟨hwl.ne.symm, mem_sdiff.mpr ⟨mem_univ _,fun hm => h l hm hwl⟩⟩
  have hc := card_le_card hsub
  rw [card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ w,hW⟩)] at hc
  have hn : 0 < (univ \ leaves G).card := card_pos.mpr ⟨w,mem_sdiff.mpr ⟨mem_univ _,hW⟩⟩
  change deg G univ w ≤ _ at hc
  omega

lemma support_dominator {l w : V} (hl : l ∈ leaves G) (hlw : G.Adj l w) :
    Dominator G w := by
  have hl1 := (mem_filter.mp hl).2
  obtain ⟨u,_,_,hu⟩ := adj_of_deg_one G hl1
  refine ⟨l,hlw.ne,?_⟩
  intro z hz
  rcases hz with rfl | hz
  · exact Or.inr hlw.symm
  · exact Or.inl ((hu z (mem_univ _) hz).trans (hu w (mem_univ _) hlw).symm)


theorem core {S : Finset V} {W k m : ℕ}
    (hn : 3 < Fintype.card V)
    (hS : ∀ v ∈ S, deg G S v ≤ 1)
    (hWP : ∀ r, Admissible G r → r ≤ W)
    (hk : 1 ≤ k)
    (hLL : ∀ x ∈ leaves G, ∀ y ∈ leaves G, ¬ G.Adj x y)
    (hm : ∀ v, Dominator G v →
      ∀ u, Dominator G u → G.Adj v u → 1 ≤ m)
    (hh : k = 1 → ∃ w, 2 ≤ deg G univ w ∧
        (univ \ leaves G).card ≤ deg G univ w) :
    S.card ≤ k*W + m := by
  classical
  let T : Finset V := univ \ S
  have ht : T.card = Fintype.card V-S.card := t_card S
  have hsN : S.card ≤ Fintype.card V := by simpa using card_le_card (subset_univ S)
  have hdeg (v : V) (hv : v ∈ S) : deg G univ v ≤ T.card+1 := by
    have h₁ := degree_parts G S v
    have h₂ := hS v hv
    have h₃ := deg_le_card G T v
    change deg G univ v = deg G S v + deg G T v at h₁
    omega
  by_cases hk2 : 2 ≤ k
  · have h2W : S.card ≤ 2*W := by
      by_cases hsmall : S.card ≤ 1
      · have h1 : 1 ≤ W := hWP 1 (admit_of_subset G (S := univ) (by rw [card_univ]; omega) (by
          intro v _
          have h := deg_le_of_nonadj G (mem_univ v) (v := v) (by exact fun h => h.ne rfl)
          rw [card_univ] at h
          omega))
        omega
      · have hadd : (S.card+1)/2 ≤ W :=
          hWP _ (admit_of_subset G (S := S) (by omega) (by
            intro v hv
            have h := hdeg v hv
            omega))
        omega
    exact (h2W.trans (Nat.mul_le_mul_right W hk2)).trans (Nat.le_add_right _ _)
  have hk1 : k=1 := by omega
  rw [hk1,one_mul]
  by_cases hm1 : 1 ≤ m
  · by_cases hsmall : S.card = 0
    · omega
    have hb : S.card-1 ≤ W := hWP _ (admit_of_subset G (S := S) (by omega) (by
      intro v hv
      have h := hdeg v hv
      omega))
    omega
  suffices H : S.card ≤ W by omega
  by_contra! hf
  obtain ⟨w,hw2,hwh⟩ := hh hk1
  have hws : w ∉ leaves G := by
    intro hw
    have he := (mem_filter.mp hw).2
    omega
  obtain ⟨l,hl,hwl⟩ := has_leaf_neighbor_of_large G hwh hws
  have hpos : 1 ≤ T.card := by
    by_contra! hc
    have he : T = ∅ := card_eq_zero.mp (by omega)
    have hu : S = univ := eq_of_subset_of_card_le (subset_univ _) (by
      rw [he,card_empty] at ht
      simpa using (by omega : Fintype.card V ≤ S.card))
    have hbad := hS w (hu.symm ▸ mem_univ w)
    rw [hu] at hbad
    omega
  obtain ⟨v,hv,hvSat⟩ : ∃ v ∈ S, deg G univ v = T.card+1 := by
    by_contra! h
    have hbad := hWP _ (admit_of_subset G (S := S) le_rfl (by
      intro x hx
      have ht1 := hdeg x hx
      have hno := h x hx
      omega))
    omega
  obtain ⟨hvD,hvAll⟩ := saturated G hS hv hvSat
  have dom_in (x : V) (hxD : Dominator G x) : x ∈ S := by
    by_contra hx
    exact hm1 (hm v hvD x hxD (hvAll x hx))
  have leaves_in (y : V) (hy : y ∈ leaves G) : y ∈ S := by
    by_contra hyn
    have hy1 := (mem_filter.mp hy).2
    have hc : S.card ≤ (insert y (S.erase v)).card := by
      rw [card_insert_of_notMem (fun h => hyn (mem_of_mem_erase h)), card_erase_of_mem hv]
      have := card_pos.mpr ⟨v,hv⟩
      omega
    apply (Nat.not_le_of_lt hf)
    apply hWP
    refine admit_of_subset G hc ?_
    intro x hx
    rcases mem_insert.mp hx with rfl | hyx
    · omega
    · have hxS := mem_of_mem_erase hyx
      have hnv := ne_of_mem_erase hyx
      have hb := hdeg x hxS
      have hno : deg G univ x ≠ T.card+1 := fun hh =>
        hnv (all_saturates_have_same_neighbor G hS hv hvSat hyn hy1 x hxS hh)
      omega
  have hwS : w ∈ S := dom_in w (support_dominator G hl hwl.symm)
  have hvBound := hdeg w hwS
  have hnonleaf (x : V) (hx : x ∈ S) (hxL : x ∉ leaves G) : x = w := by
    by_contra hxw
    have hxT : x ∉ T := fun hh => (mem_sdiff.mp hh).2 hx
    have hwT : w ∉ T := fun hh => (mem_sdiff.mp hh).2 hwS
    have hsub : insert x (insert w T) ⊆ univ \ leaves G := by
      intro y hy
      rcases mem_insert.mp hy with rfl | hh
      · exact mem_sdiff.mpr ⟨mem_univ _,hxL⟩
      rcases mem_insert.mp hh with rfl | hyT
      · exact mem_sdiff.mpr ⟨mem_univ _,hws⟩
      exact mem_sdiff.mpr ⟨mem_univ _,fun hm => (mem_sdiff.mp hyT).2 (leaves_in y hm)⟩
    have hcc := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hxw,hxT]),card_insert_of_notMem hwT] at hcc
    omega
  have hlS := leaves_in l hl
  have huniqLeaf (y : V) (hy : y ∈ leaves G) : y = l := by
    obtain ⟨z,_,hyz,_⟩ := adj_of_deg_one G (mem_filter.mp hy).2
    have hzNL : z ∉ leaves G := by
      intro hz
      exact hLL y hy z hz hyz
    have hzW := hnonleaf z (dom_in z (support_dominator G hy hyz)) hzNL
    subst z
    have h1 : deg G S w = 1 := by
      have hp : 0 < deg G S w := card_pos.mpr ⟨l,mem_filter.mpr ⟨hlS,hwl⟩⟩
      have h := hS w hwS
      omega
    obtain ⟨u,_,_,hu⟩ := adj_of_deg_one G h1
    exact (hu y (leaves_in y hy) hyz.symm).trans (hu l hlS hwl).symm
  have hCS : S ⊆ {l,w} := by
    intro y hy
    by_cases hyL : y ∈ leaves G
    · simp [huniqLeaf y hyL]
    · simp [hnonleaf y hy hyL]
  have hc := card_le_card hCS
  have hll := (mem_filter.mp hl).2
  obtain ⟨u,_,_,hu⟩ := adj_of_deg_one G hll
  have h2 := hWP 2 (admissible_two G hn hll hwl.symm
    (fun z hz => (hu z (mem_univ _) hz).trans (hu w (mem_univ _) hwl.symm).symm))
  have hpair : ({l,w} : Finset V).card = 2 := by simp [hwl.ne.symm]
  omega


lemma no_adjacent_leaves (hn : 3 < Fintype.card V) (hG : G.Connected)
    (x : V) (hx : x ∈ leaves G) (y : V) (hy : y ∈ leaves G) (hxy : G.Adj x y) :
    False := by
  obtain ⟨u,_,_,hu⟩ := adj_of_deg_one G (mem_filter.mp hx).2
  obtain ⟨v,_,_,hv⟩ := adj_of_deg_one G (mem_filter.mp hy).2
  have uy := hu y (mem_univ _) hxy
  have vx := hv x (mem_univ _) hxy.symm
  have htwo (z : V) : z = x ∨ z = y := by
    have hr := (G.reachable_iff_reflTransGen x z).mp (hG x z)
    induction hr with
    | refl => exact Or.inl rfl
    | tail _ hadj ih =>
      rcases ih with rfl | rfl
      · exact Or.inr ((hu _ (mem_univ _) hadj).trans uy.symm)
      · exact Or.inl ((hv _ (mem_univ _) hadj).trans vx.symm)
  have he : (univ : Finset V) = {x,y} := by ext z; simp [htwo z]
  have hc : Fintype.card V = 2 := by
    rw [← card_univ,he]
    simp [hxy.ne]
  omega

def sortDesc (l : List ℕ) : List ℕ := l.mergeSort (fun a b => decide (b ≤ a))
noncomputable def degreeList : List ℕ := sortDesc (univ.toList.map (deg G univ))
def hhStep : List ℕ → List ℕ
  | [] => []
  | d :: l => sortDesc ((l.take d).map (· - 1) ++ l.drop d)
def hhIter : ℕ → List ℕ → List ℕ
  | 0, l => l
  | k+1, l => hhStep (hhIter k l)

def FirstZero (k : ℕ) : Prop :=
  0 ∈ hhIter k (degreeList G) ∧
  ∀ j < k, 0 ∉ hhIter j (degreeList G)

lemma mem_degreeList {d : ℕ} : d ∈ degreeList G ↔ ∃ v, deg G univ v = d := by
  simp [degreeList,sortDesc]

lemma degreeList_desc : (degreeList G).Pairwise (fun a b => b ≤ a) := by
  simp only [degreeList, sortDesc]
  have ht (a b c : ℕ) (hab : decide (b ≤ a) = true) (hbc : decide (c ≤ b) = true) :
      decide (c ≤ a) = true := by simp_all; omega
  have htot (a b : ℕ) : (decide (b ≤ a) || decide (a ≤ b)) = true := by
    simp
    omega
  simpa using List.pairwise_mergeSort ht htot (univ.toList.map (deg G univ))

lemma countP_degreeList :
    (degreeList G).countP (fun d => d != 1) = (univ \ leaves G).card := by
  unfold degreeList sortDesc
  rw [(List.mergeSort_perm _ _).countP_eq (fun d => d != 1), List.countP_map,
    List.countP_eq_length_filter]
  let L := (univ : Finset V).toList.filter (fun v => deg G univ v != 1)
  change L.length = (univ \ leaves G).card
  have hnodup : L.Nodup := (Finset.nodup_toList _).filter _
  have he : L.toFinset = univ \ leaves G := by
    ext v
    simp [L,leaves]
  rw [← he,List.toFinset_card_of_nodup hnodup]

lemma first_step_large (hn : 3 < Fintype.card V) (hG : G.Connected)
    (hFirst : FirstZero G 1) :
    ∃ w, 2 ≤ deg G univ w ∧ (univ \ leaves G).card ≤ deg G univ w := by
  have hNoZero : 0 ∉ degreeList G := hFirst.2 0 (by decide)
  have hSomeZero : 0 ∈ hhStep (degreeList G) := hFirst.1
  have hdes := degreeList_desc G
  have hCP := countP_degreeList G
  cases he : degreeList G with
  | nil => simp [he,hhStep] at hSomeZero
  | cons d l =>
    rw [he] at hNoZero hSomeZero hdes hCP
    have hd0 : d ≠ 0 := fun hh => hNoZero (hh ▸ List.mem_cons_self ..)
    have hlow (x : ℕ) (hx : x ∈ l) : x ≠ 0 := fun hh =>
      hNoZero (List.mem_cons_of_mem _ (hh ▸ hx))
    have hAtHead : ∃ w, deg G univ w = d := (mem_degreeList G).mp (by simp [he])
    obtain ⟨w,hw⟩ := hAtHead
    have hd2 : 2 ≤ d := by
      by_contra! hd
      have h1 : d = 1 := by omega
      have hw1 : w ∈ leaves G := by simp [leaves,hw,h1]
      obtain ⟨u,_,hwu,_⟩ := adj_of_deg_one G (by omega : deg G univ w = 1)
      have huMem := (mem_degreeList G).mpr ⟨u,rfl⟩
      rw [he] at huMem
      have hlu : deg G univ u = 1 := by
        rcases List.mem_cons.mp huMem with hh | hh
        · omega
        have hb := (List.pairwise_cons.mp hdes).1 _ hh
        have h0 := hlow _ hh
        omega
      exact no_adjacent_leaves G hn hG w hw1 u (by simp [leaves,hlu]) hwu
    have htake : 1 ∈ l.take d := by
      simp only [hhStep,sortDesc,List.mem_mergeSort,List.mem_append,List.mem_map] at hSomeZero
      rcases hSomeZero with ⟨x,hx,hz⟩ | hz
      · have hnz := hlow x (List.mem_of_mem_take hx)
        have h1 : x = 1 := by omega
        simpa [← h1] using hx
      · exact (hlow 0 (List.mem_of_mem_drop hz) rfl).elim
    have hdrop0 : (l.drop d).countP (fun x => x != 1) = 0 := by
      apply List.countP_eq_zero.mpr
      intro x hx
      have hl := (List.pairwise_cons.mp hdes).2.rel_of_mem_take_of_mem_drop htake hx
      have h0 := hlow x (List.mem_of_mem_drop hx)
      have h1 : x = 1 := by omega
      simp [h1]
    have hTakeLe : (l.take d).countP (fun x => x != 1) + 1 ≤ d := by
      have hend := List.countP_le_length (p := fun x : ℕ => x != 1) (l := l.take d)
      have hf : ((l.take d).filter (fun x => x != 1)).length < (l.take d).length := by
        apply lt_of_le_of_ne (by rwa [← List.countP_eq_length_filter])
        intro heq
        have ht := List.length_filter_eq_length_iff.mp heq 1 htake
        simp at ht
      rw [← List.countP_eq_length_filter,List.length_take] at hf
      exact (Nat.succ_le_of_lt hf).trans (min_le_left ..)
    have hSplit := List.countP_append (p := fun x : ℕ => x != 1) (l₁ := l.take d) (l₂ := l.drop d)
    rw [List.take_append_drop,hdrop0,add_zero] at hSplit
    simp [show d ≠ 1 by omega, hSplit] at hCP
    exact ⟨w,by omega,by omega⟩


lemma hhIter_comm (k : ℕ) (L : List ℕ) :
    hhIter k (hhStep L) = hhIter (k+1) L := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change hhStep (hhIter k (hhStep L)) = hhStep (hhIter (k+1) L)
    rw [ih]

lemma first_zero_exists (L : List ℕ) (hN : L ≠ [])
    (hSort : L.Pairwise (fun a b => b ≤ a)) (hB : ∀ d ∈ L, d < L.length) :
    ∃ k, 0 ∈ hhIter k L := by
  classical
  induction hlen : L.length using Nat.strong_induction_on generalizing L with
  | h n ih =>
    cases L with
    | nil => exact (hN rfl).elim
    | cons d l =>
      by_cases hz : 0 ∈ d :: l
      · exact ⟨0,hz⟩
      have hd0 : 0 < d := Nat.pos_of_ne_zero (fun he => hz (he ▸ List.mem_cons_self ..))
      have hdt := hB d (List.mem_cons_self ..)
      simp only [List.length_cons] at hdt hlen
      have hdl : d ≤ l.length := by omega
      let M := (l.take d).map (· - 1) ++ l.drop d
      have hmLen : M.length = l.length := by
        simp [M,List.length_take,List.length_drop,min_eq_left hdl]
        omega
      have hsLen : (hhStep (d::l)).length = l.length := by
        rw [show hhStep (d::l) = sortDesc M by rfl,sortDesc,
          (List.mergeSort_perm _ _).length_eq,hmLen]
      have hsN : hhStep (d::l) ≠ [] := by
        intro he
        rw [he,List.length_nil] at hsLen
        omega
      have hsSort : (hhStep (d::l)).Pairwise (fun a b => b ≤ a) := by
        have ht (a b c : ℕ) (h₁ : decide (b ≤ a) = true) (h₂ : decide (c ≤ b) = true) :
            decide (c ≤ a) = true := by simp_all; omega
        have htot (a b : ℕ) : (decide (b ≤ a) || decide (a ≤ b)) = true := by simp; omega
        simpa [hhStep,sortDesc,M] using List.pairwise_mergeSort ht htot M
      have hsB (a : ℕ) (ha : a ∈ hhStep (d::l)) :
          a < (hhStep (d::l)).length := by
        rw [hsLen]
        simp only [hhStep,sortDesc,List.mem_mergeSort,List.mem_append,List.mem_map] at ha
        rcases ha with ⟨b,hb,rfl⟩ | hb
        · have hbd := (List.pairwise_cons.mp hSort).1 b (List.mem_of_mem_take hb)
          omega
        · have had := (List.pairwise_cons.mp hSort).1 a (List.mem_of_mem_drop hb)
          by_cases he : d = l.length
          · simp [he] at hb
          · omega
      obtain ⟨k,hk⟩ := ih _ (by omega : l.length < n) _ hsN hsSort hsB hsLen
      exact ⟨k+1,hhIter_comm k (d::l) ▸ hk⟩

lemma mem_degreeList_ne_zero (hn : 3 < Fintype.card V) (hG : G.Connected) :
    0 ∉ degreeList G := by
  intro h
  obtain ⟨v,hv⟩ := (mem_degreeList G).mp h
  have hnr : 1 < Fintype.card V := by omega
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hnr
  obtain ⟨z,hz⟩ := hG.preconnected.exists_adj_of_nontrivial v
  have hp : 0 < deg G univ v := card_pos.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩⟩
  omega

lemma existsFirstZero (hn : 3 < Fintype.card V) (hG : G.Connected) :
    ∃ k, 1 ≤ k ∧ FirstZero G k := by
  classical
  have hlen : (degreeList G).length = Fintype.card V := by
    simp [degreeList,sortDesc,(List.mergeSort_perm _ _).length_eq]
  have hne : degreeList G ≠ [] := by
    intro h
    rw [h,List.length_nil] at hlen
    omega
  have hex := first_zero_exists (degreeList G) hne (degreeList_desc G) (by
    intro d hd
    obtain ⟨v,hv⟩ := (mem_degreeList G).mp hd
    have hb := deg_le_of_nonadj G (mem_univ v) (v := v) (by exact fun h => h.ne rfl)
    rw [card_univ] at hb
    omega)
  let k := Nat.find hex
  refine ⟨k,?_,Nat.find_spec hex,fun j hj => Nat.find_min hex hj⟩
  by_contra! h
  have hk : k = 0 := by omega
  have hS : 0 ∈ hhIter k (degreeList G) := Nat.find_spec hex
  rw [hk] at hS
  exact mem_degreeList_ne_zero G hn hG hS

noncomputable def twoIndependenceNumber : ℕ := by
  classical
  exact ((univ : Finset V).powerset.filter
    (fun S => ∀ v ∈ S, deg G S v ≤ 1)).sup Finset.card

noncomputable def wpComplement : ℕ := by
  classical
  exact ((range (Fintype.card V + 1)).filter (Admissible G)).sup id

noncomputable def maxDegreeOfDominators : ℕ := by
  classical
  let D : Finset V := univ.filter (Dominator G)
  exact D.sup (deg G D)

noncomputable def firstHHZero : ℕ := by
  classical
  exact if h : ∃ k, 0 ∈ hhIter k (degreeList G) then Nat.find h else 0

lemma firstHHZero_spec (hn : 3 < Fintype.card V) (hG : G.Connected) :
    1 ≤ firstHHZero G ∧ FirstZero G (firstHHZero G) := by
  classical
  obtain ⟨k,hk,hkF⟩ := existsFirstZero G hn hG
  have hx : ∃ k, 0 ∈ hhIter k (degreeList G) := ⟨k,hkF.1⟩
  have heq : Nat.find hx = k := by
    apply le_antisymm (Nat.find_min' hx hkF.1)
    by_contra! he
    exact hkF.2 _ he (Nat.find_spec hx)
  simpa [firstHHZero,hx,heq] using And.intro hk hkF

/-- Written on the Wall II, Conjecture 436c. -/
theorem conjecture436c (hn : 3 < Fintype.card V) (hG : G.Connected) :
    twoIndependenceNumber G ≤ firstHHZero G * wpComplement G + maxDegreeOfDominators G := by
  classical
  unfold twoIndependenceNumber
  apply Finset.sup_le
  intro S hS
  have hs := (mem_filter.mp hS).2
  obtain ⟨hkpos,hk⟩ := firstHHZero_spec G hn hG
  apply core G hn hs ?_ hkpos (no_adjacent_leaves G hn hG) ?_ ?_
  · intro r hr
    unfold wpComplement
    apply Finset.le_sup (f := id) (b := r)
    have hc := hr.trans (card_filter_le _ _)
    rw [card_univ] at hc
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hr⟩
  · intro v hv u hu hvu
    unfold maxDegreeOfDominators
    have hm : v ∈ univ.filter (Dominator G) := mem_filter.mpr ⟨mem_univ _,hv⟩
    have huD : u ∈ univ.filter (Dominator G) := mem_filter.mpr ⟨mem_univ _,hu⟩
    have hp : 0 < deg G (univ.filter (Dominator G)) v :=
      card_pos.mpr ⟨u,mem_filter.mpr ⟨huD,hvu⟩⟩
    exact hp.trans_le (Finset.le_sup hm)
  · intro he
    rw [he] at hk
    exact first_step_large G hn hG hk

#print axioms conjecture436c

end WOW436c
