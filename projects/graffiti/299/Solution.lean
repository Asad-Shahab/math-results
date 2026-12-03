import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Combinatorics.SimpleGraph.Girth

open Finset
open scoped BigOperators

namespace WOW299
noncomputable section
local instance {α : Type*} (p : α → Prop) : DecidablePred p := Classical.decPred p

variable {V I : Type*}

/-- A transversal meets every edge of an indexed finite hypergraph. -/
def MeetsFamily (J : Finset I) (E : I → Finset V) (T : Finset V) : Prop :=
  ∀ i ∈ J, ∃ v ∈ T, v ∈ E i

/-- Reduce the 3-uniform transversal inequality to hypergraphs of incidence-degree at most 2. -/
theorem triple_cover_reduce_low_incidence
    (hsmall : ∀ {U : Finset V} {J : Finset I} {E : I → Finset V},
      (∀ i ∈ J, E i ⊆ U ∧ (E i).card = 3) →
      (∀ v ∈ U, (J.filter fun i => v ∈ E i).card ≤ 2) →
      ∃ T ⊆ U, MeetsFamily J E T ∧ 4*T.card ≤ U.card+J.card)
    (U : Finset V) (J : Finset I) (E : I → Finset V)
    (hE : ∀ i ∈ J, E i ⊆ U ∧ (E i).card = 3) :
    ∃ T ⊆ U, MeetsFamily J E T ∧ 4*T.card ≤ U.card+J.card := by
  classical
  induction hU : U.card using Nat.strong_induction_on generalizing U J with
  | h n ih =>
    by_cases hs : ∀ v ∈ U, (J.filter fun i => v ∈ E i).card ≤ 2
    · simpa [hU] using hsmall hE hs
    push Not at hs
    obtain ⟨v,hv,hnv⟩ := hs
    let A := U.erase v
    let B := J.filter fun i => v ∉ E i
    have hA : A.card < n := by
      have hh := Finset.card_erase_add_one hv
      change A.card + 1 = U.card at hh
      omega
    have hB : B.card + 3 ≤ J.card := by
      have he : B.card+(J.filter fun i => v ∈ E i).card = J.card := by
        have hh := Finset.card_filter_add_card_filter_not (s := J) (p := fun i => v ∈ E i)
        dsimp [B]
        omega
      omega
    have hBsub (i : I) (hi : i ∈ B) : E i ⊆ A ∧ (E i).card = 3 := by
      have ⟨hiJ,hiv⟩ := Finset.mem_filter.mp hi
      refine ⟨fun x hx => ?_,(hE i hiJ).2⟩
      exact Finset.mem_erase.mpr ⟨fun he => hiv (he ▸ hx),(hE i hiJ).1 hx⟩
    obtain ⟨T,hTA,hTb,hTc⟩ := ih A.card hA A B hBsub rfl
    have hvT : v ∉ T := fun hh => (Finset.mem_erase.mp (hTA hh)).1 rfl
    refine ⟨insert v T,Finset.insert_subset_iff.mpr ⟨hv,hTA.trans (Finset.erase_subset _ _)⟩,?_,?_⟩
    · intro i hi
      by_cases h : v ∈ E i
      · exact ⟨v,Finset.mem_insert_self _ _,h⟩
      · obtain ⟨z,hz,hze⟩ := hTb i (Finset.mem_filter.mpr ⟨hi,h⟩)
        exact ⟨z,Finset.mem_insert_of_mem hz,hze⟩
    · rw [Finset.card_insert_of_notMem hvT]
      omega


/-- A local reduction deletes some vertices and all edges met by the chosen set. -/
theorem triple_cover_step (U D R : Finset V) (J : Finset I) (E : I → Finset V)
    (hE : ∀ i ∈ J, E i ⊆ U ∧ (E i).card = 3)
    (hD : D ⊆ U) (hR : R ⊆ D) (hDne : D.Nonempty)
    (hdel : ∀ i ∈ J, ¬ Disjoint (E i) D → ¬ Disjoint (E i) R)
    (hcost : 4*R.card ≤ D.card+(J.filter fun i => ¬ Disjoint (E i) R).card)
    (ih : ∀ A : Finset V, A.card < U.card → ∀ B : Finset I,
      (∀ i ∈ B, E i ⊆ A ∧ (E i).card = 3) →
      ∃ T ⊆ A, MeetsFamily B E T ∧ 4*T.card ≤ A.card+B.card) :
    ∃ T ⊆ U, MeetsFamily J E T ∧ 4*T.card ≤ U.card+J.card := by
  classical
  let A := U \ D
  let B := J.filter fun i => Disjoint (E i) R
  have hA : A.card + D.card = U.card := by
    dsimp [A]
    exact Finset.card_sdiff_add_card_eq_card hD
  have hB : B.card + (J.filter fun i => ¬ Disjoint (E i) R).card = J.card :=
    Finset.card_filter_add_card_filter_not (s := J) (fun i => Disjoint (E i) R)
  have hAlt : A.card < U.card := by have := Finset.card_pos.mpr hDne; omega
  have hRest (i : I) (hi : i ∈ B) : E i ⊆ A ∧ (E i).card = 3 := by
    obtain ⟨hiJ, hiD⟩ := Finset.mem_filter.mp hi
    have hdi : Disjoint (E i) D := by
      by_contra hh
      exact hdel i hiJ hh hiD
    exact ⟨fun v hv => Finset.mem_sdiff.mpr ⟨(hE i hiJ).1 hv,
      fun hvD => Finset.disjoint_left.mp hdi hv hvD⟩,(hE i hiJ).2⟩
  obtain ⟨T,hTA,hTM,hTc⟩ := ih A hAlt B hRest
  have hTR : Disjoint T R := Finset.disjoint_left.mpr fun v hv hvR =>
    (Finset.mem_sdiff.mp (hTA hv)).2 (hR hvR)
  refine ⟨T ∪ R,Finset.union_subset (hTA.trans (Finset.sdiff_subset)) (hR.trans hD),?_,?_⟩
  · intro i hi
    by_cases hd : Disjoint (E i) R
    · obtain ⟨v,hv,hvi⟩ := hTM i (Finset.mem_filter.mpr ⟨hi,hd⟩)
      exact ⟨v,Finset.mem_union_left _ hv,hvi⟩
    · obtain ⟨v,hvi,hv⟩ := Finset.not_disjoint_iff.mp hd
      exact ⟨v,Finset.mem_union_right _ hv,hvi⟩
  · rw [Finset.card_union_of_disjoint hTR]
    omega


/-- A hypergraph with no isolated vertices and with every incidence equal to two is the
only remaining case of the transversal inequality after the local deletions. -/
theorem triple_cover_reduce_two_regular
    (hcycle : ∀ (U : Finset V) (J : Finset I) (E : I → Finset V),
      (∀ i ∈ J, E i ⊆ U ∧ (E i).card = 3) →
      (∀ v ∈ U, (J.filter fun i => v ∈ E i).card = 2) →
      U.Nonempty →
      ∃ D R : Finset V, D ⊆ U ∧ R ⊆ D ∧ D.Nonempty ∧
      (∀ i ∈ J, ¬ Disjoint (E i) D → ¬ Disjoint (E i) R) ∧
      4*R.card ≤ D.card+(J.filter fun i => ¬ Disjoint (E i) R).card)
    (U : Finset V) (J : Finset I) (E : I → Finset V)
    (hE : ∀ i ∈ J, E i ⊆ U ∧ (E i).card = 3) :
    ∃ T ⊆ U, MeetsFamily J E T ∧ 4*T.card ≤ U.card+J.card := by
  classical
  induction hU : U.card using Nat.strong_induction_on generalizing U J with
  | h n ih =>
    rw [← hU]
    have ind (A : Finset V) (hlt : A.card < U.card) (B : Finset I)
        (hb : ∀ i ∈ B, E i ⊆ A ∧ (E i).card = 3) :
        ∃ T ⊆ A, MeetsFamily B E T ∧ 4*T.card ≤ A.card+B.card :=
      ih A.card (hU ▸ hlt) A B hb rfl
    let F (v : V) := J.filter fun i => v ∈ E i
    have hit (v : V) : (J.filter fun i => ¬ Disjoint (E i) ({v} : Finset V)) = F v := by
      ext i
      simp [F]
    have memF {v : V} {i : I} : i ∈ F v ↔ i ∈ J ∧ v ∈ E i :=
      Finset.mem_filter
    by_cases hs : ∃ v ∈ U, 3 ≤ (F v).card
    · obtain ⟨v,hv,hv3⟩ := hs
      apply triple_cover_step U {v} {v} J E hE (Finset.singleton_subset_iff.mpr hv)
        (Subset.refl _) (Finset.singleton_nonempty _)
        (fun _ _ h => h) _ ind
      rw [hit,Finset.card_singleton]
      omega
    push Not at hs
    by_cases hz : ∃ v ∈ U, (F v).card = 0
    · obtain ⟨v,hv,hv0⟩ := hz
      apply triple_cover_step U {v} ∅ J E hE (Finset.singleton_subset_iff.mpr hv)
        (Finset.empty_subset _) (Finset.singleton_nonempty _) _ (by simp) ind
      intro i hi hd
      exfalso
      have hvE : v ∈ E i := by simpa using hd
      exact Finset.notMem_empty i (Finset.card_eq_zero.mp hv0 ▸ memF.mpr ⟨hi,hvE⟩)
    push Not at hz
    by_cases ho : ∃ v ∈ U, (F v).card = 1
    · obtain ⟨v,hv,hv1⟩ := ho
      obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hv1
      have hvi : i ∈ F v := hi.symm ▸ Finset.mem_singleton_self i
      obtain ⟨hiJ,hviE⟩ := memF.mp hvi
      by_cases ht : ∃ w ∈ E i, (F w).card = 2
      · obtain ⟨w,hw,hw2⟩ := ht
        have hvw : v ≠ w := by intro he; subst w; omega
        have hvD : v ∈ ({v,w} : Finset V) := by simp
        have hwD : w ∈ ({v,w} : Finset V) := by simp
        have hwu := (hE i hiJ).1 hw
        apply triple_cover_step U {v,w} {w} J E hE
          (Finset.insert_subset_iff.mpr ⟨hv,Finset.singleton_subset_iff.mpr hwu⟩)
          (Finset.singleton_subset_iff.mpr hwD) ⟨v,hvD⟩ _ _ ind
        · intro j hj hd
          obtain ⟨z,hzj,hzD⟩ := Finset.not_disjoint_iff.mp hd
          have hz : z = v ∨ z = w := by simpa using hzD
          rcases hz with h | h
          · subst z
            have hjF := (memF (v := v)).mpr ⟨hj,hzj⟩
            rw [hi,Finset.mem_singleton] at hjF
            subst j
            simpa using hw
          · subst z
            simpa using hzj
        · rw [hit,hw2]
          simp [Finset.card_insert_of_notMem (show v ∉ ({w} : Finset V) by simpa using hvw)]
      · push Not at ht
        apply triple_cover_step U (E i) {v} J E hE (hE i hiJ).1
          (Finset.singleton_subset_iff.mpr hviE) ⟨v,hviE⟩ _ _ ind
        · intro j hj hd
          obtain ⟨z,hzj,hzi⟩ := Finset.not_disjoint_iff.mp hd
          have hzU := (hE i hiJ).1 hzi
          have hz1 : (F z).card = 1 := by
            have := hs z hzU
            have := hz z hzU
            have := ht z hzi
            omega
          obtain ⟨k,hk⟩ := Finset.card_eq_one.mp hz1
          have hiF : i ∈ F z := memF.mpr ⟨hiJ,hzi⟩
          have hjF : j ∈ F z := memF.mpr ⟨hj,hzj⟩
          rw [hk,Finset.mem_singleton] at hiF hjF
          obtain rfl : j = i := hjF.trans hiF.symm
          simpa using hviE
        · rw [hit,hv1,(hE i hiJ).2]
          simp
    push Not at ho
    by_cases hne : U.Nonempty
    · obtain ⟨D,R,hDU,hRD,hDn,hdel,hcost⟩ := hcycle U J E hE
        (fun v hv => by change (F v).card = 2; have h1 := hs v hv; have h2 := ho v hv; have h3 := hz v hv; omega) hne
      exact triple_cover_step U D R J E hE hDU hRD hDn hdel hcost ind
    · refine ⟨∅,Finset.empty_subset _,?_,by simp⟩
      intro i hi
      obtain ⟨v,hv⟩ := Finset.card_pos.mp (by rw [(hE i hi).2]; decide : 0 < (E i).card)
      exact (hne ⟨v,(hE i hi).1 hv⟩).elim


/-- A minimum cycle in the incidence graph gives this purely finite-set deletion certificate.
Its even-indexed ports hit consecutive pairs; in the odd case one outward port hits two more. -/
theorem cycle_deletion_certificate (U : Finset V) (J : Finset I) (E : I → Finset V)
    (k : ℕ) (hk : 2 ≤ k) (e : ℕ → I) (p : ℕ → V)
    (he : Set.InjOn e {i | i < k}) (hp : Set.InjOn p {i | i < k})
    (heJ : ∀ i < k, e i ∈ J) (hpU : ∀ i < k, p i ∈ U)
    (hleft : ∀ i < k, p i ∈ E (e i))
    (hright : ∀ i, i+1 < k → p i ∈ E (e (i+1)))
    (hfoot : ∀ i < k, ∀ j ∈ J, p i ∈ E j → j ∈ (Finset.range k).image e)
    (hout : k % 2 = 1 → ∃ z ∈ U, ∃ j ∈ J,
      z ∈ E (e (k-1)) ∧ z ∈ E j ∧ z ∉ (Finset.range k).image p ∧
        j ∉ (Finset.range k).image e) :
    ∃ D R : Finset V, D ⊆ U ∧ R ⊆ D ∧ D.Nonempty ∧
      (∀ i ∈ J, ¬ Disjoint (E i) D → ¬ Disjoint (E i) R) ∧
      4*R.card ≤ D.card+(J.filter fun i => ¬ Disjoint (E i) R).card := by
  classical
  let D := (Finset.range k).image p
  let R := (Finset.range (k/2)).image (fun i => p (2*i))
  let C := (Finset.range k).image e
  have subD : D ⊆ U := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
    exact hpU i (Finset.mem_range.mp hi)
  have subR : R ⊆ D := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
    have hi' := Finset.mem_range.mp hi
    exact Finset.mem_image.mpr ⟨2*i,Finset.mem_range.mpr (by omega),rfl⟩
  have dne : D.Nonempty := ⟨p 0,Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by omega),rfl⟩⟩
  have cd : D.card = k := by
    rw [Finset.card_image_of_injOn (f := p) (fun _ ha _ hb h => hp (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) h),Finset.card_range]
  have cc : C.card = k := by
    rw [Finset.card_image_of_injOn (f := e) (fun _ ha _ hb h => he (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) h),Finset.card_range]
  have cr : R.card ≤ k/2 := Finset.card_image_le.trans_eq (Finset.card_range _)
  have foot (i : I) (hi : i ∈ J) (h : ¬ Disjoint (E i) D) : i ∈ C := by
    obtain ⟨v,hv,hvD⟩ := Finset.not_disjoint_iff.mp h
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hvD
    exact hfoot j (Finset.mem_range.mp hj) i hi hv
  have pairs (i : ℕ) (hi : i < 2*(k/2)) : ¬ Disjoint (E (e i)) R := by
    have hpR : p (2*(i/2)) ∈ R :=
      Finset.mem_image.mpr ⟨i/2,Finset.mem_range.mpr (by omega),rfl⟩
    apply Finset.not_disjoint_iff.mpr
    refine ⟨_,?_,hpR⟩
    by_cases h : i % 2 = 0
    · have heq : 2*(i/2) = i := by omega
      rw [heq]
      exact hleft i (by omega)
    · have heq : 2*(i/2)+1 = i := by omega
      have hlt : 2*(i/2)+1 < k := by omega
      simpa only [heq] using hright (2*(i/2)) hlt
  by_cases parity : k % 2 = 0
  · have cHit : C ⊆ J.filter (fun i => ¬ Disjoint (E i) R) := by
      intro i hi
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hi
      have ht' := Finset.mem_range.mp ht
      exact Finset.mem_filter.mpr ⟨heJ t ht',pairs t (by omega)⟩
    refine ⟨D,R,subD,subR,dne,fun i hi h => (Finset.mem_filter.mp (cHit (foot i hi h))).2,?_⟩
    have hc' := Finset.card_le_card cHit
    omega
  · obtain ⟨z,hz,j,hj,hzlast,hzj,hzD,hjC⟩ := hout (by omega)
    let D' := insert z D
    let R' := insert z R
    have cHit : insert j C ⊆ J.filter (fun i => ¬ Disjoint (E i) R') := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | h
      · exact Finset.mem_filter.mpr ⟨hj, Finset.not_disjoint_iff.mpr
          ⟨z,hzj,Finset.mem_insert_self _ _⟩⟩
      · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp h
        have ht' := Finset.mem_range.mp ht
        refine Finset.mem_filter.mpr ⟨heJ t ht',?_⟩
        by_cases ht'' : t < 2*(k/2)
        · obtain ⟨v,hv,hvR⟩ := Finset.not_disjoint_iff.mp (pairs t ht'')
          exact Finset.not_disjoint_iff.mpr ⟨v,hv,Finset.mem_insert_of_mem hvR⟩
        · have heq : t = k-1 := by omega
          rw [heq]
          exact Finset.not_disjoint_iff.mpr ⟨z,hzlast,Finset.mem_insert_self _ _⟩
    refine ⟨D',R',Finset.insert_subset_iff.mpr ⟨hz,subD⟩,Finset.insert_subset_insert _ subR,
      ⟨z,Finset.mem_insert_self _ _⟩,?_,?_⟩
    · intro i hi hd
      obtain ⟨v,hvi,hvD⟩ := Finset.not_disjoint_iff.mp hd
      rcases Finset.mem_insert.mp hvD with hh | h
      · subst v
        exact Finset.not_disjoint_iff.mpr ⟨z,hvi,Finset.mem_insert_self _ _⟩
      · have hiC := foot i hi (Finset.not_disjoint_iff.mpr ⟨v,hvi,h⟩)
        exact (Finset.mem_filter.mp (cHit (Finset.mem_insert_of_mem hiC))).2
    · have hc' := Finset.card_le_card cHit
      have hcj : (insert j C).card = C.card + 1 := Finset.card_insert_of_notMem hjC
      rw [hcj] at hc'
      have hzR : z ∉ R := fun h => hzD (subR h)
      have hd' : D'.card = D.card + 1 := Finset.card_insert_of_notMem hzD
      have hr' : R'.card = R.card + 1 := Finset.card_insert_of_notMem hzR
      change 4*R'.card ≤ D'.card + (J.filter fun i => ¬ Disjoint (E i) R').card
      omega


theorem graph_not_acyclic_of_two_neighbors {W : Type*} [Fintype W] [Nonempty W]
    (G : SimpleGraph W) (h : ∀ v : W, ∃ x y : W, x ≠ y ∧ G.Adj v x ∧ G.Adj v y) :
    ¬ G.IsAcyclic := by
  classical
  intro hacyc
  obtain ⟨u,v,p,hp,hm⟩ := SimpleGraph.Walk.exists_isPath_forall_isPath_length_le_length G
  obtain ⟨x,y,hxy,hx,hy⟩ := h u
  have aux (w : W) (hw : G.Adj u w) : w = p.snd := by
    apply hacyc.eq_snd_of_adj_start hp hw
    by_contra hnot
    have hp' := hp.cons hnot (h := hw.symm)
    have hh := hm _ _ (p.cons hw.symm) hp'
    simp at hh
  exact hxy ((aux _ hx).trans (aux _ hy).symm)

theorem shortest_cycle_no_inner_shortcut {W : Type*} {G : SimpleGraph W}
    {a : W} {w : G.Walk a a} (hc : w.IsCycle) (hmin : G.girth = w.length)
    {j : ℕ} (hj : 2 ≤ j) (hj' : j + 1 < w.length) :
    ¬ G.Adj a (w.getVert j) := by
  intro h
  have hpath : (w.take j).IsPath := hc.isPath_take (by omega)
  have hl : (w.take j).length = j := by simp [SimpleGraph.Walk.take_length, Nat.min_eq_left (by omega : j ≤ w.length)]
  have hne : w.take j ≠ h.toWalk := by
    intro he
    have hh := congrArg SimpleGraph.Walk.length he
    simp [hl] at hh
    omega
  obtain ⟨b,_,_,c,hc',hlen⟩ := hpath.exists_isCycle_length_le_add_of_ne h.isPath_toWalk hne
  have := hc'.girth_le_length
  simp at hlen
  omega


theorem two_regular_deletion (U : Finset V) (J : Finset I) (E : I → Finset V)
    (hE : ∀ i ∈ J, E i ⊆ U ∧ (E i).card = 3)
    (hdeg : ∀ v ∈ U, (J.filter fun i => v ∈ E i).card = 2)
    (hne : U.Nonempty) :
    ∃ D R : Finset V, D ⊆ U ∧ R ⊆ D ∧ D.Nonempty ∧
      (∀ i ∈ J, ¬ Disjoint (E i) D → ¬ Disjoint (E i) R) ∧
      4*R.card ≤ D.card+(J.filter fun i => ¬ Disjoint (E i) R).card := by
  classical
  let F (v : V) := J.filter fun i => v ∈ E i
  have find_other {i : I} {z : V} (hi : i ∈ J) (hz : z ∈ E i) :
      ∃ j ∈ J, j ≠ i ∧ z ∈ E j := by
    have hc : (F z).card = 2 := hdeg z ((hE i hi).1 hz)
    have hiF : i ∈ F z := Finset.mem_filter.mpr ⟨hi,hz⟩
    have hpos : 0 < ((F z).erase i).card := by
      have := Finset.card_erase_add_one hiF
      omega
    obtain ⟨j,hj⟩ := Finset.card_pos.mp hpos
    obtain ⟨hne',hjF⟩ := Finset.mem_erase.mp hj
    exact ⟨j,(Finset.mem_filter.mp hjF).1,hne',(Finset.mem_filter.mp hjF).2⟩
  have exact_two {i j : I} {z : V} (hi : i ∈ J) (hj : j ∈ J) (hij : i ≠ j)
      (hzi : z ∈ E i) (hzj : z ∈ E j) : F z = {i,j} := by
    have hs : ({i,j} : Finset I) ⊆ F z := by
      simp [F,Finset.insert_subset_iff,hi,hj,hzi,hzj]
    have hc : (F z).card = 2 := hdeg z ((hE i hi).1 hzi)
    exact (Finset.eq_of_subset_of_card_le hs (by simp [hc,Finset.card_pair hij])).symm
  by_cases hm : ∃ i ∈ J, ∃ j ∈ J, i ≠ j ∧ ∃ x ∈ E i, ∃ y ∈ E i,
      x ≠ y ∧ x ∈ E j ∧ y ∈ E j
  · obtain ⟨i,hi,j,hj,hij,x,hxi,y,hyi,hxy,hxj,hyj⟩ := hm
    have hxF := exact_two hi hj hij hxi hxj
    have hyF := exact_two hi hj hij hyi hyj
    refine ⟨{x,y},{x},?_,by simp,⟨x,by simp⟩,?_,?_⟩
    · exact Finset.insert_subset_iff.mpr ⟨(hE i hi).1 hxi,Finset.singleton_subset_iff.mpr ((hE i hi).1 hyi)⟩
    · intro l hl hd
      obtain ⟨z,hzl,hzD⟩ := Finset.not_disjoint_iff.mp hd
      have hz : z = x ∨ z = y := by simpa using hzD
      rcases hz with hz | hz
      · subst z
        simpa using hzl
      · subst z
        have hF : l ∈ F y := Finset.mem_filter.mpr ⟨hl,hzl⟩
        rw [hyF] at hF
        have hx : l ∈ F x := hxF.symm ▸ hF
        simpa using (Finset.mem_filter.mp hx).2
    · change 4*({x} : Finset V).card ≤ ({x,y} : Finset V).card +
        (J.filter fun l => ¬ Disjoint (E l) ({x} : Finset V)).card
      have eq : (J.filter fun l => ¬ Disjoint (E l) ({x} : Finset V)) = F x := by
        ext l
        simp [F]
      rw [eq,hxF,Finset.card_pair hxy,Finset.card_pair hij,Finset.card_singleton]
  push Not at hm
  have unique_port {i j : I} (hi : i ∈ J) (hj : j ∈ J) (hij : i ≠ j)
      {x y : V} (hxi : x ∈ E i) (hxj : x ∈ E j) (hyi : y ∈ E i) (hyj : y ∈ E j) :
      x = y := by
    by_contra hxy
    exact hm i hi j hj hij x hxi y hyi hxy hxj hyj
  let G : SimpleGraph (↑J) :=
    { Adj := fun i j => i ≠ j ∧ ∃ z, z ∈ E i.val ∧ z ∈ E j.val
      symm := ⟨fun {i j} ⟨hn,z,hi,hj⟩ => ⟨hn.symm,z,hj,hi⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have gdeg (i : ↑J) : ∃ j k : ↑J, j ≠ k ∧ G.Adj i j ∧ G.Adj i k := by
    obtain ⟨x,y,z,hxy,hxz,hyz,he⟩ := Finset.card_eq_three.mp (hE i.val i.property).2
    have hxi : x ∈ E i.val := by rw [he]; simp
    have hyi : y ∈ E i.val := by rw [he]; simp
    obtain ⟨j,hj,hji,hxj⟩ := find_other i.property hxi
    obtain ⟨k,hk,hki,hyk⟩ := find_other i.property hyi
    refine ⟨⟨j,hj⟩,⟨k,hk⟩,?_,
      ⟨fun h => hji ((congrArg Subtype.val h).symm),x,hxi,hxj⟩,
      ⟨fun h => hki ((congrArg Subtype.val h).symm),y,hyi,hyk⟩⟩
    intro h
    obtain rfl : j = k := congrArg Subtype.val h
    exact hxy (unique_port i.property hj hji.symm hxi hxj hyi hyk)
  obtain ⟨v,hv⟩ := hne
  have hF : (F v).card = 2 := hdeg v hv
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (by omega : 0 < (F v).card)
  let _ : Nonempty (↑J) := ⟨⟨j,(Finset.mem_filter.mp hj).1⟩⟩
  obtain ⟨a,w,hw,hwmin⟩ := SimpleGraph.exists_girth_eq_length.mpr
    (graph_not_acyclic_of_two_neighbors G gdeg)
  let k := w.length
  have hk : 3 ≤ k := hw.three_le_length
  let es (i : ℕ) := w.getVert (i+1)
  let e (i : ℕ) := (es i).val
  have es_inj : Set.InjOn es {i | i < k} := by
    intro i hi l hl h
    have hh := hw.getVert_injOn (show 1 ≤ i+1 ∧ i+1 ≤ w.length by change i < k at hi; omega)
      (show 1 ≤ l+1 ∧ l+1 ≤ w.length by change l < k at hl; omega) h
    omega
  have e_inj : Set.InjOn e {i | i < k} := by
    intro i hi l hl hh
    exact es_inj hi hl (Subtype.ext hh)
  have last : es (k-1) = a := by
    dsimp only [es]
    have h : k-1+1 = w.length := by change k-1+1=k; omega
    rw [h]
    exact w.getVert_length
  let next (i : ℕ) := if i + 1 < k then es (i+1) else es 0
  have adj (i : ℕ) (hi : i < k) : G.Adj (es i) (next i) := by
    by_cases h : i+1<k
    · simp only [next,ite_eq_left h,es]
      exact w.adj_getVert_succ (i := i+1) h
    · have hi' : i = k-1 := by omega
      rw [hi',last]
      have hn : ¬ k - 1 + 1 < k := by omega
      simp only [next,ite_eq_right hn,es]
      simpa using w.adj_getVert_succ (i := 0) (by omega : 0 < w.length)
  let p (i : ℕ) : V := if hi : i < k then Classical.choose (adj i hi).2 else v
  have p_mem (i : ℕ) (hi : i < k) : p i ∈ E (e i) ∧ p i ∈ E (next i).val := by
    simpa only [p,dite_eq_left hi] using Classical.choose_spec (adj i hi).2
  have next_mem (i : ℕ) (hi : i < k) : (next i).val ∈ (Finset.range k).image e := by
    by_cases h : i+1<k
    · exact Finset.mem_image.mpr ⟨i+1,Finset.mem_range.mpr h,by simp [next,h,e]⟩
    · exact Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by omega),by simp [next,h,e]⟩
  have p_foot (i : ℕ) (hi : i < k) :
      F (p i) = {e i,(next i).val} :=
    exact_two (es i).property (next i).property
      (fun h => (adj i hi).1 (Subtype.ext h)) (p_mem i hi).1 (p_mem i hi).2
  have p_inj : Set.InjOn p {i | i < k} := by
    intro i hi l hl h
    change i < k at hi
    change l < k at hl
    have hFw := p_foot i hi
    have hFl := p_foot l hl
    rw [h,hFl] at hFw
    have hiF : e i ∈ ({e l,(next l).val} : Finset I) := hFw.symm ▸ (by simp)
    have hlF : e l ∈ ({e i,(next i).val} : Finset I) := hFw ▸ (by simp)
    by_contra hne
    have hne' : e i ≠ e l := fun heq => hne (e_inj hi hl heq)
    have hcross : e l = (next i).val := by simpa [Finset.mem_insert,Finset.mem_singleton,hne'.symm] using hlF
    have hcross' : e i = (next l).val := by simpa [Finset.mem_insert,Finset.mem_singleton,hne'] using hiF
    have back (b c : ℕ) (hb : b < k) (hc : c < k) (hbc : e c = (next b).val) :
        c = (if b+1<k then b+1 else 0) := by
      by_cases ht : b+1<k
      · simp only [ht,ite_eq_left]
        exact e_inj hc ht (by simpa [next,ht,e] using hbc)
      · simp only [ht]
        exact e_inj hc (show 0 < k by omega) (by simpa [next,ht,e] using hbc)
    have hh1 := back i l hi hl hcross
    have hh2 := back l i hl hi hcross'
    split_ifs at hh1 hh2 <;> omega
  apply cycle_deletion_certificate U J E k (by omega) e p e_inj p_inj
    (fun i _ => (es i).property)
    (fun i hi => (hE (e i) (es i).property).1 (p_mem i hi).1)
    (fun i hi => (p_mem i hi).1)
  · intro i hi
    simpa [next,hi,e] using (p_mem i (by omega)).2
  · intro i hi l hl hpl
    have hF : l ∈ F (p i) := Finset.mem_filter.mpr ⟨hl,hpl⟩
    rw [p_foot i hi] at hF
    have hh : l = e i ∨ l = (next i).val := by simpa using hF
    rcases hh with rfl | rfl
    · exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩
    · exact next_mem i hi
  · intro _
    -- The extra port at the last edge is distinct from both incident cycle ports.
    let prev := p (k-2)
    let fin := p (k-1)
    have hnprev : k-2+1<k := by omega
    have hnfin : ¬ k-1+1<k := by omega
    have hp_prev : prev ∈ E a.val := by
      have h := (p_mem (k-2) (by omega)).2
      have hindex : k-2+1 = k-1 := by omega
      simpa only [next,ite_eq_left hnprev,hindex,last] using h
    have hp_fin : fin ∈ E a.val := by
      simpa only [e,last] using (p_mem (k-1) (by omega)).1
    have hf0 : fin ∈ E (es 0).val := by
      simpa only [next,ite_eq_right hnfin] using (p_mem (k-1) (by omega)).2
    have hpf : prev ≠ fin := by
      intro hh
      have := p_inj (show k-2<k by omega) (show k-1<k by omega) hh
      omega
    have hsub : ({prev,fin} : Finset V) ⊆ E a.val := by
      simp [Finset.insert_subset_iff,hp_prev,hp_fin]
    have hpos : 0 < (E a.val \ {prev,fin}).card := by
      have hh := Finset.card_sdiff_add_card_eq_card hsub
      rw [Finset.card_pair hpf,(hE a.val a.property).2] at hh
      omega
    obtain ⟨z,hz⟩ := Finset.card_pos.mp hpos
    obtain ⟨hza,hznot⟩ := Finset.mem_sdiff.mp hz
    have hzprev : z ≠ prev := by simpa using (fun hh => hznot (Finset.mem_insert.mpr (Or.inl hh)) : z ≠ prev)
    have hzfin : z ≠ fin := fun hh => hznot (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hh)))
    obtain ⟨b,hb,hba,hzb⟩ := find_other a.property hza
    have hbC : b ∉ (Finset.range k).image e := by
      intro h
      obtain ⟨l,hl,hel⟩ := Finset.mem_image.mp h
      have hl' := Finset.mem_range.mp hl
      have hnadj : G.Adj a (es l) := ⟨fun hh => hba (hel.symm.trans (congrArg Subtype.val hh).symm),
        z,hza,(show z ∈ E (e l) by rw [hel]; exact hzb)⟩
      by_cases h0 : l = 0
      · subst l
        exact hzfin (unique_port a.property (es 0).property (fun q => hba (hel.symm.trans q.symm))
          hza (show z ∈ E (e 0) by rw [hel]; exact hzb) hp_fin hf0)
      by_cases hh : l = k-1
      · have h' : e l = a.val := by simp only [e,hh,last]
        exact hba (hel.symm.trans h')
      by_cases hh : l = k-2
      · have h' : prev ∈ E (e l) := by simpa only [hh] using (p_mem (k-2) (by omega)).1
        exact hzprev (unique_port a.property (es l).property (fun q => hba (hel.symm.trans q.symm))
          hza ((show z ∈ E (e l) by rw [hel]; exact hzb)) hp_prev h')
      exact shortest_cycle_no_inner_shortcut hw hwmin (j := l+1)
        (by omega) (by change l+1+1<k; omega) hnadj
    refine ⟨z,(hE _ a.property).1 hza,b,hb,?_,hzb,?_,hbC⟩
    · simpa only [e,last] using hza
    · intro hh
      obtain ⟨l,hl,hlz⟩ := Finset.mem_image.mp hh
      have hhF : b ∈ F (p l) := Finset.mem_filter.mpr ⟨hb,hlz.symm ▸ hzb⟩
      have hl' := Finset.mem_range.mp hl
      rw [p_foot l hl'] at hhF
      have hh' : b = e l ∨ b = (next l).val := by simpa using hhF
      apply hbC
      rcases hh' with rfl | rfl
      · exact Finset.mem_image.mpr ⟨l,hl,rfl⟩
      · exact next_mem l hl'


theorem triple_cover (U : Finset V) (J : Finset I) (E : I → Finset V)
    (hE : ∀ i ∈ J, E i ⊆ U ∧ (E i).card = 3) :
    ∃ T ⊆ U, MeetsFamily J E T ∧ 4*T.card ≤ U.card+J.card :=
  triple_cover_reduce_two_regular two_regular_deletion U J E hE

/-- Short constraints use private filler vertices; long constraints can be truncated. -/
theorem bounded_cover [Nonempty V] (U : Finset V) (J : Finset I) (E : I → Finset V)
    (hE : ∀ i ∈ J, E i ⊆ U ∧ (E i).Nonempty) :
    ∃ T ⊆ U, MeetsFamily J E T ∧
      4*T.card ≤ U.card+J.card+∑ i ∈ J, (3-(E i).card) := by
  classical
  have trunc (i : I) : ∃ S ⊆ E i, S.card = min 3 (E i).card :=
    Finset.exists_subset_card_eq (min_le_right _ _)
  choose S hS hSc using trunc
  let L (K : Finset V) : Finset (V ⊕ (I × ℕ)) := K.image Sum.inl
  let P (i : I) : Finset (V ⊕ (I × ℕ)) :=
    (Finset.range (3-(E i).card)).image fun t => Sum.inr (i,t)
  have cL (K : Finset V) : (L K).card = K.card :=
    Finset.card_image_of_injective _ Sum.inl_injective
  have cP (i : I) : (P i).card = 3-(E i).card := by
    rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd (Sum.inr.inj h)),Finset.card_range]
  have disj (K : Finset V) (i : I) : Disjoint (L K) (P i) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hx'
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨t,ht,hh⟩ := Finset.mem_image.mp hx'
    cases hh
  let A := L U ∪ J.biUnion P
  let B (i : I) := L (S i) ∪ P i
  have hB (i : I) (hi : i ∈ J) : B i ⊆ A ∧ (B i).card = 3 := by
    refine ⟨Finset.union_subset ?_ ?_,?_⟩
    · exact (Finset.image_subset_image ((hS i).trans (hE i hi).1)).trans (Finset.subset_union_left)
    · exact (Finset.subset_biUnion_of_mem P hi).trans (Finset.subset_union_right)
    · show (L (S i) ∪ P i).card = 3
      rw [Finset.card_union_of_disjoint (disj _ _),cL,cP,hSc]
      omega
  obtain ⟨R,hRA,hRB,hRc⟩ := triple_cover A J B hB
  let a (i : I) : V := if h : i ∈ J then (hE i h).2.choose else Classical.choice inferInstance
  have ha (i : I) (hi : i ∈ J) : a i ∈ E i := by
    simpa only [a,dite_eq_left hi] using (hE i hi).2.choose_spec
  let f : V ⊕ (I × ℕ) → V := Sum.elim id fun q => a q.1
  refine ⟨R.image f,?_,?_,?_⟩
  · intro x hx
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hx
    rcases Finset.mem_union.mp (hRA hq) with hh | hh
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hh
      exact hv
    · obtain ⟨i,hi,hqi⟩ := Finset.mem_biUnion.mp hh
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hqi
      exact (hE i hi).1 (ha i hi)
  · intro i hi
    obtain ⟨q,hq,hqi⟩ := hRB i hi
    refine ⟨f q,Finset.mem_image_of_mem _ hq,?_⟩
    rcases Finset.mem_union.mp hqi with hh | hh
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hh
      exact hS i hv
    · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hh
      exact ha i hi
  · have hA : A.card ≤ U.card+∑ i ∈ J, (3-(E i).card) := by
      calc
        _ ≤ (L U).card + (J.biUnion P).card := Finset.card_union_le _ _
        _ ≤ U.card + ∑ i ∈ J, (P i).card := by rw [cL]; gcongr; exact Finset.card_biUnion_le
        _ = _ := by simp_rw [cP]
    have hc : (R.image f).card ≤ R.card := Finset.card_image_le
    omega


/-- A cover with two cost bounds, obtained by choosing the smaller of two constructions. -/
theorem two_strategy_cover [Nonempty V] (R A : Finset V) (P Q : Finset I) (F : I → Finset V)
    (hAR : A ⊆ R) (hPQ : Disjoint P Q) (hq : R.card = A.card+Q.card)
    (hF : ∀ i ∈ P ∪ Q, F i ⊆ R ∧ (F i).Nonempty)
    (hP : ∀ i ∈ P, ¬ Disjoint (F i) A)
    (hQ : ∀ i ∈ Q, 2 ≤ (F i).card) :
    ∃ T ⊆ R, MeetsFamily (P ∪ Q) F T ∧
      12*T.card ≤ 6*R.card + 4*P.card +
        2*(P.filter fun i => (F i).card = 1).card +
        3*(Q.filter fun i => (F i).card = 2).card := by
  classical
  let b (i : I) := 3 - (F i).card
  let p1 := (P.filter fun i => (F i).card = 1).card
  let q2 := (Q.filter fun i => (F i).card = 2).card
  have padding_p : ∑ i ∈ P, b i ≤ P.card + p1 := by
    calc
      _ ≤ ∑ i ∈ P, (1+(if (F i).card = 1 then 1 else 0)) := by
        apply Finset.sum_le_sum
        intro i hi
        have hc := Finset.card_pos.mpr (hF i (Finset.mem_union_left _ hi)).2
        dsimp [b]
        split_ifs <;> omega
      _ = _ := by simp [Finset.sum_add_distrib, p1, Finset.sum_boole]
  have padding_q : ∑ i ∈ Q, b i = q2 := by
    calc
      _ = ∑ i ∈ Q, (if (F i).card = 2 then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hc := hQ i hi
        dsimp [b]
        split_ifs <;> omega
      _ = _ := by simp [q2,Finset.sum_boole]
  obtain ⟨T,hTR,hT,hTc⟩ := bounded_cover R (P ∪ Q) F hF
  have ht : 4*T.card ≤ R.card+2*P.card+Q.card+p1+q2 := by
    change 4*T.card ≤ R.card+(P ∪ Q).card+∑ i ∈ P ∪ Q,b i at hTc
    rw [Finset.card_union_of_disjoint hPQ,Finset.sum_union hPQ,padding_q] at hTc
    omega
  let Q' := Q.filter fun i => Disjoint (F i) A
  have hQsub : Q' ⊆ Q := Finset.filter_subset _ _
  have hF' (i : I) (hi : i ∈ Q') : F i ⊆ R \ A ∧ (F i).Nonempty := by
    obtain ⟨hiQ,hiD⟩ := Finset.mem_filter.mp hi
    have h := hF i (Finset.mem_union_right _ hiQ)
    exact ⟨fun v hv => Finset.mem_sdiff.mpr ⟨h.1 hv,fun hvA => Finset.disjoint_left.mp hiD hv hvA⟩,h.2⟩
  obtain ⟨W,hWR,hW,hWc⟩ := bounded_cover (R \ A) Q' F hF'
  have szQ : Q'.card ≤ Q.card := Finset.card_le_card hQsub
  have szR : (R \ A).card + A.card = R.card := Finset.card_sdiff_add_card_eq_card hAR
  have padQ : ∑ i ∈ Q', b i ≤ q2 := by
    rw [← padding_q]
    exact Finset.sum_le_sum_of_subset hQsub
  have hw : 4*(A ∪ W).card ≤ 2*R.card+2*A.card+q2 := by
    have hcard := Finset.card_union_le A W
    change 4*W.card ≤ (R \ A).card+Q'.card+∑ i ∈ Q',b i at hWc
    omega
  have hAW : MeetsFamily (P ∪ Q) F (A ∪ W) := by
    intro i hi
    by_cases h : Disjoint (F i) A
    · have hiQ : i ∈ Q := by
        rcases Finset.mem_union.mp hi with hp | hq'
        · exact (hP i hp h).elim
        · exact hq'
      obtain ⟨v,hv,hvi⟩ := hW i (Finset.mem_filter.mpr ⟨hiQ,h⟩)
      exact ⟨v,Finset.mem_union_right _ hv,hvi⟩
    · obtain ⟨v,hvi,hv⟩ := Finset.not_disjoint_iff.mp h
      exact ⟨v,Finset.mem_union_left _ hv,hvi⟩
  by_cases hsmall : T.card ≤ (A ∪ W).card
  · exact ⟨T,hTR,hT,by change 12*T.card ≤ 6*R.card+4*P.card+2*p1+3*q2; omega⟩
  · exact ⟨A ∪ W,Finset.union_subset hAR (hWR.trans Finset.sdiff_subset),hAW,
      by change 12*(A ∪ W).card ≤ 6*R.card+4*P.card+2*p1+3*q2; omega⟩


section graph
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


/-- Domination bound for a non-star, after choosing the smaller of two covers. -/
theorem nonstar_domination (hG : G.Connected) (hn : 2 < Fintype.card V)
    (hc : TotalDominating G (Finset.univ \ Leaves G)) :
    ∃ T : Finset V, TotalDominating G T ∧
      12*T.card ≤ 6*Fintype.card V + 4*(Leaves G).card +
        3*(Finset.univ.filter fun v => G.degree v = 2).card := by
  classical
  let L := Leaves G
  let S := Supports G
  let R : Finset V := Finset.univ \ (L ∪ S)
  let D := Finset.univ.filter fun v => G.degree v = 2
  let yes (v : V) := ∃ w ∈ S, G.Adj v w
  let P := S.filter fun v => ¬yes v
  let A := R.filter yes
  let Q := R \ A
  let F (v : V) := G.neighborFinset v ∩ R
  have mr {v : V} : v ∈ R ↔ v ∉ L ∧ v ∉ S := by simp [R]
  have mf {v w : V} : w ∈ F v ↔ G.Adj v w ∧ w ∈ R := by simp [F]
  have mp {v : V} : v ∈ P ↔ v ∈ S ∧ ¬yes v := Finset.mem_filter
  have mq {v : V} : v ∈ Q ↔ v ∈ R ∧ ¬yes v := by
    simp only [Q,A,Finset.mem_sdiff,Finset.mem_filter]
    exact ⟨fun ⟨h1,h2⟩ => ⟨h1,fun h => h2 ⟨h1,h⟩⟩,
      fun ⟨h1,h2⟩ => ⟨h1,fun h => h2 h.2⟩⟩
  have hPQ : Disjoint P Q := Finset.disjoint_left.mpr fun v hp hq =>
    (mr.mp (mq.mp hq).1).2 (mp.mp hp).1
  have hAR : A ⊆ R := Finset.filter_subset _ _
  have hq : R.card = A.card+Q.card := by
    have hh : Q.card + A.card = R.card := Finset.card_sdiff_add_card_eq_card hAR
    omega
  have hP (v : V) (hv : v ∈ P) : ¬ Disjoint (F v) A := by
    obtain ⟨w,hw,hvw⟩ := hc v
    have hnL := (Finset.mem_sdiff.mp hw).2
    have hP := mp.mp hv
    have hnS : w ∉ S := fun hh => hP.2 ⟨w,hh,hvw⟩
    have hR : w ∈ R := mr.mpr ⟨hnL,hnS⟩
    exact Finset.not_disjoint_iff.mpr ⟨w,mf.mpr ⟨hvw,hR⟩,
      Finset.mem_filter.mpr ⟨hR,v,hP.1,hvw.symm⟩⟩
  have q_full (v : V) (hv : v ∈ Q) : F v = G.neighborFinset v := by
    ext w
    rw [mf,SimpleGraph.mem_neighborFinset]
    refine ⟨And.left,fun h => ⟨h,mr.mpr ⟨?_,?_⟩⟩⟩
    · intro hw
      exact (mr.mp (mq.mp hv).1).2 ((mem_supports G).mpr
        ⟨w,(mem_leaf_neighbors G).mpr ⟨h,(mem_leaves G).mp hw⟩⟩)
    · intro hw
      exact (mq.mp hv).2 ⟨w,hw,h⟩
  have hQ (v : V) (hv : v ∈ Q) : 2 ≤ (F v).card := by
    have hd := degree_pos_of_connected_large G hG hn v
    have hno : G.degree v ≠ 1 := fun h => (mr.mp (mq.mp hv).1).1 ((mem_leaves G).mpr h)
    rw [q_full v hv,SimpleGraph.card_neighborFinset_eq_degree]
    omega
  have hF (v : V) (hv : v ∈ P ∪ Q) : F v ⊆ R ∧ (F v).Nonempty := by
    refine ⟨Finset.inter_subset_right,?_⟩
    rcases Finset.mem_union.mp hv with h | h
    · obtain ⟨w,hw,_⟩ := Finset.not_disjoint_iff.mp (hP v h)
      exact ⟨w,hw⟩
    · exact Finset.card_pos.mp (by have := hQ v h; omega)
  let P1 := P.filter fun v => (F v).card = 1
  let Q2 := Q.filter fun v => (F v).card = 2
  let Bad := P1.filter fun v => 2 ≤ (LeafNeighbors G v).card
  let Good := P1.filter fun v => ¬ 2 ≤ (LeafNeighbors G v).card
  have goodbad : Bad.card + Good.card = P1.card := Finset.card_filter_add_card_filter_not _
  have badS : Bad ⊆ S := fun v h => (mp.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).1
  have sb : S.card+Bad.card ≤ L.card :=
    supports_budget G badS (fun v hv => (Finset.mem_filter.mp hv).2)
  have hGc : Good ⊆ D := by
    intro v hv
    obtain ⟨hp1,hnl⟩ := Finset.mem_filter.mp hv
    obtain ⟨hp,hfc⟩ := Finset.mem_filter.mp hp1
    obtain ⟨hs,hns⟩ := mp.mp hp
    have hlc : (LeafNeighbors G v).card = 1 := by
      have := Finset.card_pos.mpr ((mem_supports G).mp hs)
      omega
    have hdis : Disjoint (LeafNeighbors G v) (F v) := Finset.disjoint_left.mpr fun w hw hf =>
      (mr.mp (mf.mp hf).2).1 ((mem_leaves G).mpr ((mem_leaf_neighbors G).mp hw).2)
    have hex : LeafNeighbors G v ∪ F v = G.neighborFinset v := by
      ext w
      rw [Finset.mem_union,mem_leaf_neighbors,mf,SimpleGraph.mem_neighborFinset]
      constructor
      · exact fun h => h.elim And.left And.left
      · intro h
        by_cases hd : G.degree w = 1
        · exact Or.inl ⟨h,hd⟩
        · exact Or.inr ⟨h,mr.mpr ⟨fun hx => hd ((mem_leaves G).mp hx),fun hx => hns ⟨w,hx,h⟩⟩⟩
    have hcd : G.degree v = 2 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree,← hex,Finset.card_union_of_disjoint hdis,hlc,hfc]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hcd⟩
  have hQc : Q2 ⊆ D := by
    intro v hv
    obtain ⟨hq,hf⟩ := Finset.mem_filter.mp hv
    rw [q_full v hq,SimpleGraph.card_neighborFinset_eq_degree] at hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩
  have hGQ : Disjoint Good Q2 :=
    hPQ.mono (fun _ h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1)
      (Finset.filter_subset _ _)
  have allc := Finset.card_le_card (Finset.union_subset hGc hQc)
  rw [Finset.card_union_of_disjoint hGQ] at allc
  have budget : S.card+P1.card+Q2.card ≤ L.card+D.card := by omega
  let _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨W,hWR,hW,hWc⟩ := two_strategy_cover R A P Q F hAR hPQ hq hF hP hQ
  refine ⟨S ∪ W,?_,?_⟩
  · intro v
    by_cases hl : v ∈ L
    · obtain ⟨w,hw,-⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp ((mem_leaves G).mp hl)
      have hs : w ∈ S := (mem_supports G).mpr
        ⟨v,(mem_leaf_neighbors G).mpr ⟨hw.symm,(mem_leaves G).mp hl⟩⟩
      exact ⟨w,Finset.mem_union_left _ hs,hw⟩
    by_cases hy : yes v
    · obtain ⟨w,hw,hvw⟩ := hy
      exact ⟨w,Finset.mem_union_left _ hw,hvw⟩
    have hv : v ∈ P ∪ Q := by
      by_cases hs : v ∈ S
      · exact Finset.mem_union_left _ (mp.mpr ⟨hs,hy⟩)
      · exact Finset.mem_union_right _ (mq.mpr ⟨mr.mpr ⟨hl,hs⟩,hy⟩)
    obtain ⟨w,hw,hvw⟩ := hW v hv
    exact ⟨w,Finset.mem_union_right _ hw,(mf.mp hvw).1⟩
  · have hn' : R.card + (L.card+S.card) = Fintype.card V := by
      have ss := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (L ∪ S))
      change R.card + (L ∪ S).card = (Finset.univ : Finset V).card at ss
      rwa [Finset.card_union_of_disjoint (leaves_supports_disjoint G hG hn),Finset.card_univ] at ss
    have hPS : P.card ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)
    have hSL : S.card ≤ L.card := by omega
    have hh := Finset.card_union_le S W
    change 12*W.card ≤ 6*R.card+4*P.card+2*P1.card+3*Q2.card at hWc
    change 12*(S ∪ W).card ≤ 6*Fintype.card V+4*L.card+3*D.card
    omega

end graph


/-- Weighted combination of the two transversal constructions. -/
theorem domination_arithmetic
    {g n l d s r r1 p p1 q2 : ℕ}
    (hn : n = l + s + r) (hsl : s ≤ l) (hps : p ≤ s)
    (hbudget : p1 + q2 + s ≤ l + d)
    (hfirst : 4 * g + r1 ≤ 4*s + 2*r + 2*p + p1 + q2)
    (hsecond : 4 * g ≤ 4*s + 2*r + 2*r1 + q2) :
    12 * g ≤ 6*n + 4*l + 3*d := by omega

/-- If all degree-one and degree-two vertices fit in the annihilation set. -/
theorem conclude_when_low_degrees_fit
    {g a n l d : ℕ}
    (hg : 12*g ≤ 6*n+4*l+3*d)
    (ha : (3*n + 2*l+d)/6 ≤ a) :
    g ≤ a+d := by omega

/-- If the annihilation cutoff is among the degree-two vertices. -/
theorem conclude_when_cutoff_two
    {g a n l d : ℕ}
    (hg : 12*g ≤ 6*n+4*l+3*d) (hcore : g+l ≤ n)
    (ha : 3*(n+d)/4 ≤ a+d) :
    g ≤ a+d := by
  by_cases h : 2*l ≤ n
  · omega
  · omega

theorem annihilation_bound_cutoff_two
    {a l d h m : ℕ}
    (hl : l ≤ m) (hm : l+2*d+3*h ≤ 2*m)
    (ha : l+(m-l)/2 ≤ a) :
    3*(l+d+h+d)/4 ≤ a+d := by omega

/-- Check the integral target for the number of high-degree vertices to select. -/
theorem annihilation_count_cutoff_high
    {l d h : ℕ} (k : ℕ) (hk : k=(3*(l+d+h)+2*l+d)/6-(l+d)) :
    k ≤ h ∧ (k = 0 ∨ 6*k+l+2*d ≤ 3*h) := by omega


/-- Selecting the k points of smallest weight costs at most k times the global average. -/
theorem exists_subset_weight_le_average {V : Type*} (U : Finset V) (f : V → ℕ)
    (k : ℕ) (hk : k ≤ U.card) :
    ∃ W ⊆ U, W.card = k ∧ U.card * (∑ v ∈ W, f v) ≤ k * (∑ v ∈ U, f v) := by
  classical
  let F := U.powersetCard k
  obtain ⟨W,hW,hmin⟩ := Finset.exists_min_image F (fun W => ∑ v ∈ W, f v)
    (by simpa [F,Finset.powersetCard_nonempty] using hk)
  have ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hW
  refine ⟨W,hsub,hcard,?_⟩
  let R := U \ W
  have hpoint (x : V) (hx : x ∈ W) (y : V) (hy : y ∈ R) : f x ≤ f y := by
    have ⟨hyU,hyW⟩ := Finset.mem_sdiff.mp hy
    let W' := insert y (W.erase x)
    have hyE : y ∉ W.erase x := fun h => hyW (Finset.mem_of_mem_erase h)
    have hsub' : W' ⊆ U := by
      simp only [W',Finset.insert_subset_iff]
      exact ⟨hyU, (Finset.erase_subset _ _).trans hsub⟩
    have hc' : W'.card = k := by
      rw [show W' = insert y (W.erase x) by rfl,Finset.card_insert_of_notMem hyE]
      exact (Finset.card_erase_add_one hx).trans hcard
    have hh := hmin W' (Finset.mem_powersetCard.mpr ⟨hsub',hc'⟩)
    dsimp [W'] at hh
    rw [Finset.sum_insert hyE] at hh
    have he := Finset.sum_erase_add W f hx
    omega
  have hmul : R.card * (∑ v ∈ W, f v) ≤ W.card * (∑ v ∈ R, f v) := by
    calc
      R.card * (∑ v ∈ W, f v) = ∑ x ∈ W, ∑ _ ∈ R, f x := by
        simp [Finset.mul_sum]
      _ ≤ ∑ x ∈ W, ∑ y ∈ R, f y := by
        exact Finset.sum_le_sum (fun x hx => Finset.sum_le_sum (fun y hy => hpoint x hx y hy))
      _ = W.card * (∑ v ∈ R, f v) := by simp
  have hc := Finset.card_sdiff_add_card_eq_card hsub
  have hs : (∑ v ∈ R, f v) + (∑ v ∈ W, f v) = ∑ v ∈ U, f v :=
    Finset.sum_sdiff hsub
  change R.card + W.card = U.card at hc
  rw [←hc,←hs,←hcard,Nat.add_mul,Nat.mul_add]
  exact Nat.add_le_add_right hmul _


theorem exists_affordable_high_degrees {V : Type*} (H : Finset V) (f : V → ℕ)
    {l d m : ℕ} (hfit : l+2*d ≤ m)
    (hweight : l+2*d+(∑ v ∈ H,f v) = 2*m)
    (hdeg : ∀ v ∈ H, 3 ≤ f v) :
    ∃ W ⊆ H, W.card = (3*(l+d+H.card)+2*l+d)/6-(l+d) ∧
      l+2*d+(∑ v ∈ W,f v) ≤ m := by
  classical
  let h := H.card
  let k := (3*(l+d+h)+2*l+d)/6-(l+d)
  have ⟨hkh, hk⟩ := annihilation_count_cutoff_high (l := l) (d := d) (h := h) k rfl
  by_cases hkz : k = 0
  · exact ⟨∅,Finset.empty_subset _,by simpa using hkz.symm,by simpa using hfit⟩
  have hk := hk.resolve_left hkz
  obtain ⟨W,hWH,hWc,hWsum⟩ := exists_subset_weight_le_average H f k hkh
  refine ⟨W,hWH,hWc,?_⟩
  let x := ∑ v ∈ H, f v
  let y := ∑ v ∈ W, f v
  have hx : 3*h ≤ x := by
    have hz := Finset.sum_le_sum (s := H) (f := fun _ => 3) (fun v hv => hdeg v hv)
    simpa [h,x,Nat.mul_comm] using hz
  change h*y ≤ k*x at hWsum
  change l+2*d+x = 2*m at hweight
  change l+2*d+y ≤ m
  have hk' : l+2*d ≤ 3*(h-2*k) := by omega
  have hh : 0 < h := by omega
  have hm1 := Nat.mul_le_mul_right h hk'
  have hm2 := Nat.mul_le_mul_left (h-2*k) hx
  have hmul : (l+2*d)*h ≤ (h-2*k)*x := by
    rw [Nat.mul_comm 3 (h-2*k),Nat.mul_assoc] at hm1
    exact hm1.trans hm2
  have hlo : (l+2*d)*h+2*k*x ≤ h*x := by
    have he : (h-2*k) + 2*k = h := by omega
    have he' := congrArg (fun n : ℕ => n*x) he
    rw [Nat.add_mul] at he'
    omega
  have he2 := congrArg (fun n : ℕ => n*h) hweight
  rw [Nat.add_mul] at he2
  have hy : (l+2*d+y)*h ≤ m*h := by
    rw [Nat.add_mul]
    have h3 : 2*(k*x) = 2*k*x := by rw [Nat.mul_assoc]
    rw [← h3, Nat.mul_comm h x] at hlo
    rw [Nat.mul_comm h y] at hWsum
    nlinarith
  exact ((Nat.mul_le_mul_right_iff hh).mp hy)


/-- Any cardinality satisfying the two dominating-set bounds is affordable up to degree two. -/
theorem exists_annihilating_comparison {V : Type*} [Fintype V] (f : V → ℕ) (m g : ℕ)
    (pos : ∀ v, 0 < f v)
    (hand : ∑ v, f v = 2*m)
    (leaves_le : (Finset.univ.filter fun v => f v = 1).card ≤ m)
    (bound : 12*g ≤ 6*Fintype.card V +
      4*(Finset.univ.filter fun v => f v = 1).card +
      3*(Finset.univ.filter fun v => f v = 2).card)
    (core : g+(Finset.univ.filter fun v => f v = 1).card ≤ Fintype.card V) :
    ∃ W : Finset V, (∑ v ∈ W, f v) ≤ m ∧
      g ≤ W.card+(Finset.univ.filter fun v => f v = 2).card := by
  classical
  let L := Finset.univ.filter fun v => f v = 1
  let D := Finset.univ.filter fun v => f v = 2
  let H := Finset.univ.filter fun v => 3 ≤ f v
  have memL {v : V} : v ∈ L ↔ f v = 1 := by simp [L]
  have memD {v : V} : v ∈ D ↔ f v = 2 := by simp [D]
  have memH {v : V} : v ∈ H ↔ 3 ≤ f v := by simp [H]
  have ld : Disjoint L D := Finset.disjoint_left.mpr fun _ hl hd => by
    have := memL.mp hl
    have := memD.mp hd
    omega
  have ldh : Disjoint (L ∪ D) H := Finset.disjoint_left.mpr fun _ h hh => by
    have := memH.mp hh
    rcases Finset.mem_union.mp h with hl | hd
    · have := memL.mp hl; omega
    · have := memD.mp hd; omega
  have whole : L ∪ D ∪ H = Finset.univ := by
    ext v
    have := pos v
    simp only [Finset.mem_union,memL,memD,memH,Finset.mem_univ,iff_true]
    omega
  have hc : L.card + D.card + H.card = Fintype.card V := by
    simpa only [Finset.card_union_of_disjoint ldh,Finset.card_union_of_disjoint ld,Finset.card_univ] using congrArg Finset.card whole
  have sumL : ∑ v ∈ L, f v = L.card := by
    calc
      _ = ∑ _ ∈ L, 1 := Finset.sum_congr rfl fun _ h => memL.mp h
      _ = _ := by simp
  have sumD {K : Finset V} (hK : K ⊆ D) : ∑ v ∈ K, f v = 2*K.card := by
    calc
      _ = ∑ _ ∈ K, 2 := Finset.sum_congr rfl fun _ h => memD.mp (hK h)
      _ = _ := by simp [Nat.mul_comm]
  have sw : L.card + 2*D.card + ∑ v ∈ H, f v = 2*m := by
    have h2 : (∑ v ∈ L ∪ D ∪ H, f v) = 2*m := by simpa only [whole] using hand
    rw [Finset.sum_union ldh,Finset.sum_union ld,sumL,sumD (Subset.refl _)] at h2
    exact h2
  change L.card ≤ m at leaves_le
  change 12*g ≤ 6*Fintype.card V+4*L.card+3*D.card at bound
  change g+L.card ≤ Fintype.card V at core
  change ∃ W : Finset V, _ ≤ m ∧ g ≤ W.card+D.card
  by_cases fit : L.card+2*D.card ≤ m
  · obtain ⟨W,hWH,hWc,hWsum⟩ := exists_affordable_high_degrees H f fit sw
      (fun _ hv => memH.mp hv)
    have hdis : Disjoint (L ∪ D) W := ldh.mono_right hWH
    refine ⟨L ∪ D ∪ W,?_,?_⟩
    · rwa [Finset.sum_union hdis,Finset.sum_union ld,sumL,sumD (Subset.refl _)]
    · rw [Finset.card_union_of_disjoint hdis,Finset.card_union_of_disjoint ld,hWc]
      omega
  · have hcut : (m-L.card)/2 ≤ D.card := by omega
    obtain ⟨W,hWD,hWc⟩ := Finset.exists_subset_card_eq hcut
    have hdis : Disjoint L W := ld.mono_right hWD
    have hH : 3*H.card ≤ ∑ v ∈ H, f v := by
      simpa [Nat.mul_comm] using
        (Finset.sum_le_sum (s := H) (f := fun _ => 3) (fun _ h => memH.mp h))
    have hm : L.card+2*D.card+3*H.card ≤ 2*m := by omega
    have hcomp : 3*(Fintype.card V+D.card)/4 ≤ L.card+(m-L.card)/2+D.card := by omega
    refine ⟨L ∪ W,?_,?_⟩
    · rw [Finset.sum_union hdis,sumL,sumD hWD,hWc]
      omega
    · rw [Finset.card_union_of_disjoint hdis,hWc]
      exact conclude_when_cutoff_two bound core hcomp


section finalResult
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The least cardinality of a total dominating subset. -/
def totalDominationNumber : ℕ := sInf {k : ℕ | ∃ T : Finset V, TotalDominating G T ∧ T.card = k}

/-- The largest cardinality of a set whose degree sum is at most the edge count. -/
def annihilationNumber : ℕ :=
  sSup {k : ℕ | ∃ W : Finset V, (∑ v ∈ W, G.degree v) ≤ G.edgeFinset.card ∧ W.card = k}

theorem graffiti_pc_299_witness (hG : G.Connected) (hn : 2 < Fintype.card V) :
    ∃ T W : Finset V, TotalDominating G T ∧
      (∑ v ∈ W, G.degree v) ≤ G.edgeFinset.card ∧
      T.card ≤ W.card+(Finset.univ.filter fun v => G.degree v = 2).card := by
  classical
  let K : Finset V := Finset.univ \ Leaves G
  have kcount : K.card + (Leaves G).card = Fintype.card V := by
    have h : K.card + (Leaves G).card = (Finset.univ : Finset V).card :=
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
    simpa only [Finset.card_univ] using h
  by_cases hc : TotalDominating G K
  · obtain ⟨T,hT,hTb⟩ := nonstar_domination G hG hn hc
    let U := if T.card ≤ K.card then T else K
    have hU : TotalDominating G U := by
      dsimp [U]
      split_ifs <;> assumption
    have hb : U.card ≤ T.card ∧ U.card ≤ K.card := by
      dsimp [U]
      split_ifs <;> omega
    have hb' : 12*U.card ≤ 6*Fintype.card V + 4*(Leaves G).card +
        3*(Finset.univ.filter fun v => G.degree v = 2).card := by omega
    have hk' : U.card + (Leaves G).card ≤ Fintype.card V := by omega
    obtain ⟨W,hw,hcmp⟩ := exists_annihilating_comparison (fun v => G.degree v) G.edgeFinset.card U.card
      (degree_pos_of_connected_large G hG hn) G.sum_degrees_eq_twice_card_edges
      (leaves_le_edges G hG hn) (by simpa only [Leaves] using hb')
      (by simpa only [Leaves] using hk')
    exact ⟨U,W,hU,hw,hcmp⟩
  · unfold TotalDominating at hc
    push Not at hc
    obtain ⟨a,ha⟩ := hc
    have hl (v : V) (hv : G.Adj a v) : G.degree v = 1 := by
      by_contra hn'
      have hvK : v ∈ K := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hh => hn' ((mem_leaves G).mp hh)⟩
      exact ha v hvK hv
    have star := star_of_no_nonleaf_neighbor G hG hl
    obtain ⟨w,hw⟩ := (G.degree_pos_iff_exists_adj a).mp (degree_pos_of_connected_large G hG hn a)
    have hsub : (Finset.univ.erase a : Finset V) ⊆ Leaves G := by
      intro x hx
      exact (mem_leaves G).mpr (star x (Finset.mem_erase.mp hx).1).2
    have hlc := Finset.card_le_card hsub
    have ha' := Finset.card_erase_add_one (Finset.mem_univ a)
    rw [Finset.card_univ] at ha'
    have hl2 : 2 ≤ (Leaves G).card := by omega
    have hsum : ∑ v ∈ Leaves G, G.degree v = (Leaves G).card := by
      calc
        _ = ∑ _ ∈ Leaves G, 1 := Finset.sum_congr rfl fun _ h => (mem_leaves G).mp h
        _ = _ := by simp
    refine ⟨{a,w},Leaves G,?_,?_,?_⟩
    · intro v
      by_cases h : v = a
      · subst v
        exact ⟨w,by simp,hw⟩
      · exact ⟨a,by simp,(star v h).1.symm⟩
    · exact hsum.le.trans (leaves_le_edges G hG hn)
    · rw [Finset.card_pair hw.ne]
      omega

/-- Graffiti.pc 299, in the original full generality. -/
theorem graffiti_pc_299 (hG : G.Connected) (hn : 2 < Fintype.card V) :
    totalDominationNumber G ≤ annihilationNumber G+
      (Finset.univ.filter fun v => G.degree v = 2).card := by
  obtain ⟨T,W,hT,hW,hb⟩ := graffiti_pc_299_witness G hG hn
  have ht : totalDominationNumber G ≤ T.card :=
    Nat.sInf_le (show T.card ∈ {k : ℕ | ∃ U : Finset V, TotalDominating G U ∧ U.card = k} from ⟨T,hT,rfl⟩)
  have bb : BddAbove {k : ℕ | ∃ U : Finset V,
      (∑ v ∈ U, G.degree v) ≤ G.edgeFinset.card ∧ U.card = k} := by
    refine ⟨Fintype.card V,?_⟩
    rintro k ⟨U,_,rfl⟩
    exact Finset.card_le_univ _
  have hw : W.card ≤ annihilationNumber G :=
    le_csSup bb (show W.card ∈ {k : ℕ | ∃ U : Finset V,
      (∑ v ∈ U, G.degree v) ≤ G.edgeFinset.card ∧ U.card = k} from ⟨W,hW,rfl⟩)
  omega

end finalResult
#print axioms triple_cover
#print axioms graffiti_pc_299_witness
#print axioms graffiti_pc_299

end
end WOW299
