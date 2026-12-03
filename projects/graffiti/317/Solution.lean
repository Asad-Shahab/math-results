import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith

open Finset
open scoped BigOperators Sym2

namespace WOW317
noncomputable section
local instance {α : Type*} (p : α → Prop) : DecidablePred p := Classical.decPred p

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

def ECount (G : SimpleGraph V) : ℕ := G.edgeSet.ncard

theorem eCount_eq (G : SimpleGraph V) [DecidableRel G.Adj] : ECount G = G.edgeFinset.card :=
  Set.ncard_eq_toFinset_card' _

def Total (S : Finset V) : Prop := ∀ v, ∃ w ∈ S, G.Adj v w

def MinimalTotal (S : Finset V) : Prop :=
  Total G S ∧ ∀ v ∈ S, ¬ Total G (S.erase v)

def WellTotal : Prop :=
  ∀ S : Finset V, MinimalTotal G S → ∀ T : Finset V, Total G T → S.card ≤ T.card

omit [Fintype V] in
theorem has_private {S : Finset V} (hs : MinimalTotal G S) {v : V} (hv : v ∈ S) :
    ∃ w, G.Adj w v ∧ ∀ x ∈ S, G.Adj w x → x = v := by
  classical
  have hn := hs.2 v hv
  unfold Total at hn
  push Not at hn
  obtain ⟨w,hw⟩ := hn
  obtain ⟨x,hx,hwx⟩ := hs.1 w
  have aux (y : V) (hy : y ∈ S) (hwy : G.Adj w y) : y = v := by
    by_contra! h
    exact hw y (Finset.mem_erase.mpr ⟨h,hy⟩) hwy
  exact ⟨w, (aux x hx hwx) ▸ hwx,aux⟩

/-- The directed missing edges from private witnesses yield a useful counting bound. -/
theorem private_edge_budget (S : Finset V) (w : V → V) (hs2 : 2 ≤ S.card)
    (hw : ∀ v ∈ S, G.Adj (w v) v ∧ ∀ x ∈ S, G.Adj (w v) x → x = v) :
    S.card*(S.card-2) + S.card*(S.filter fun v => w v ∉ S).card ≤ 2*ECount Gᶜ := by
  classical
  let B := S.filter fun v => w v ∉ S
  let E : Finset (V × V) := Finset.univ.filter fun p => Gᶜ.Adj p.1 p.2
  let F (v : V) : Finset (V × V) :=
    ((S.erase v).erase (w v)).image fun x => (w v,x)
  let H (v : V) : Finset (V × V) :=
    (S.erase v).image fun x => (x,w v)
  have inj : Set.InjOn w (↑S : Set V) := by
    intro x hx y hy hxy
    exact ((hw x hx).2 y hy (hxy.symm ▸ (hw y hy).1)).symm
  have disjF : (↑S : Set V).PairwiseDisjoint F := by
    intro v hv x hx he
    refine Finset.disjoint_left.mpr ?_
    intro p hp hp'
    obtain ⟨y,_,h⟩ := Finset.mem_image.mp hp
    obtain ⟨z,_,h'⟩ := Finset.mem_image.mp hp'
    exact he (inj hv hx (congrArg Prod.fst (h.trans h'.symm)))
  have disjH : (↑B : Set V).PairwiseDisjoint H := by
    intro v hv x hx he
    refine Finset.disjoint_left.mpr ?_
    intro p hp hp'
    obtain ⟨y,_,h⟩ := Finset.mem_image.mp hp
    obtain ⟨z,_,h'⟩ := Finset.mem_image.mp hp'
    exact he (inj (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hx).1
      (congrArg Prod.snd (h.trans h'.symm)))
  have hFH : Disjoint (S.biUnion F) (B.biUnion H) := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp hq
    obtain ⟨v,hv,hpv⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨u,hu,hqu⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hpv
    obtain ⟨y,_,he⟩ := Finset.mem_image.mp hqu
    have h := (Finset.mem_filter.mp hu).2
    have he' : w u = x := congrArg Prod.snd he
    rw [he'] at h
    exact h (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
  have both : S.biUnion F ∪ B.biUnion H ⊆ E := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨v,hv,hpv⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hpv
      obtain ⟨hxw,hxv⟩ := Finset.mem_erase.mp hx
      obtain ⟨hxv,hxs⟩ := Finset.mem_erase.mp hxv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hxw.symm,fun ha => hxv ((hw v hv).2 x hxs ha)⟩
    · obtain ⟨v,hv,hpv⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hpv
      obtain ⟨hxv,hxs⟩ := Finset.mem_erase.mp hx
      obtain ⟨hvs,hvw⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h => hvw (show w v ∈ S by simpa only [← (show x = w v from h)] using hxs),
        fun ha => hxv ((hw v hvs).2 x hxs ha.symm)⟩
  have f_low (v : V) (hv : v ∈ S) :
      S.card-2+(if w v ∉ S then 1 else 0) ≤ (F v).card := by
    have he := Finset.card_erase_add_one hv
    have hinj : Function.Injective (fun x : V => (w v,x)) := fun _ _ h => congrArg Prod.snd h
    simp only [F,Finset.card_image_of_injective _ hinj]
    by_cases hb : w v ∉ S
    · rw [ite_eq_left hb,Finset.erase_eq_of_notMem (fun h => hb (Finset.mem_of_mem_erase h))]
      simp only [Finset.card_erase_of_mem hv]
      omega
    · rw [ite_eq_right hb]
      by_cases hm : w v ∈ S.erase v
      · have hh := Finset.card_erase_add_one hm
        omega
      · rw [Finset.erase_eq_of_notMem hm]
        omega
  have h_low (v : V) (hv : v ∈ B) : (H v).card = S.card-1 := by
    have hinj : Function.Injective (fun x : V => (x,w v)) := fun _ _ h => congrArg Prod.fst h
    have he := Finset.card_erase_add_one (Finset.mem_filter.mp hv).1
    simp only [H,Finset.card_image_of_injective _ hinj]
    omega
  have hfcount : S.card*(S.card-2)+B.card ≤ ∑ v ∈ S,(F v).card := by
    have := Finset.sum_le_sum (fun v hv => f_low v hv)
    rwa [Finset.sum_add_distrib,Finset.sum_boole,Finset.sum_const,smul_eq_mul] at this
  have hhcount : (∑ v ∈ B,(H v).card) = B.card*(S.card-1) := by
    rw [Finset.sum_congr rfl (fun v hv => h_low v hv),Finset.sum_const,smul_eq_mul]
  have cnt := Finset.card_le_card both
  rw [Finset.card_union_of_disjoint hFH,Finset.card_biUnion disjF,Finset.card_biUnion disjH,hhcount] at cnt
  have ce : E.card = 2*ECount Gᶜ := by rw [eCount_eq]; exact Gᶜ.two_mul_card_edgeFinset.symm
  have eq : B.card + B.card*(S.card-1) = S.card*B.card := by
    by_cases hzero : S.card = 0
    · have hb : B.card ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)
      simp [hzero,show B.card = 0 by omega]
    · have one : 1+(S.card-1)=S.card := by omega
      calc
        B.card + B.card*(S.card-1) = B.card*(1+(S.card-1)) := by rw [Nat.mul_add,Nat.mul_one]
        _ = _ := by rw [one,Nat.mul_comm]
  rw [ce] at cnt
  change S.card*(S.card-2) + S.card*B.card ≤ _
  omega


theorem edge_complement_count (G : SimpleGraph V) :
    ECount G+ECount Gᶜ = (Fintype.card V).choose 2 := by
  classical
  have hdis : Disjoint G.edgeFinset Gᶜ.edgeFinset := by
    refine Finset.disjoint_left.mpr ?_
    intro e he hf
    induction e using Sym2.inductionOn with
    | _ x y =>
      have ha : G.Adj x y := SimpleGraph.mem_edgeFinset.mp he
      have hb : Gᶜ.Adj x y := SimpleGraph.mem_edgeFinset.mp hf
      exact hb.2 ha
  have hEq : G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [mem_union,SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet,SimpleGraph.compl_adj, SimpleGraph.top_adj]
      exact ⟨fun h => h.elim (fun h => h.ne) And.left,fun h => by by_cases h' : G.Adj x y; exact Or.inl h'; exact Or.inr ⟨h,h'⟩⟩
  rw [eCount_eq,eCount_eq,← Finset.card_union_of_disjoint hdis,hEq]
  exact SimpleGraph.card_edgeFinset_top_eq_card_choose_two

theorem edge_complement_induce_le (U : Finset V) :
    ECount (Gᶜ.induce (↑U : Set V)) ≤ ECount Gᶜ := by
  classical
  rw [eCount_eq,eCount_eq]
  have h := SimpleGraph.map_edgeFinset_induce (G := Gᶜ) (s := (↑U : Set V))
  have h2 := congrArg Finset.card h
  simp only [Finset.card_map] at h2
  calc
    _ = (Gᶜ.edgeFinset ∩ (↑U : Set V).toFinset.sym2).card := by convert h2
    _ ≤ _ := Finset.card_le_card Finset.inter_subset_left

omit [Fintype V] in
theorem induce_compl_eq (U : Finset V) :
    (G.induce (↑U : Set V))ᶜ = Gᶜ.induce (↑U : Set V) := by
  ext x y
  change (x ≠ y ∧ ¬G.Adj x.val y.val) ↔ (x.val ≠ y.val ∧ ¬G.Adj x.val y.val)
  exact and_congr_left' (not_congr Subtype.ext_iff)

theorem induced_tree_small (U : Finset V) (ht : (G.induce (↑U : Set V)).IsTree)
    (hM : ECount Gᶜ ≤ U.card) :
    U.card ≤ 4 ∧ ECount Gᶜ ≤ 4 := by
  classical
  have he : ECount (G.induce (↑U : Set V))+1 = U.card := by
    have hh : Fintype.card ↥(↑U : Set V) = U.card := Fintype.card_coe U
    have hh' := ht.card_edgeFinset
    simpa only [eCount_eq,hh] using hh'
  have hc := edge_complement_count (G.induce (↑U : Set V))
  have hc' : ECount (G.induce (↑U : Set V))ᶜ = ECount (Gᶜ.induce (↑U : Set V)) := by
    exact congrArg ECount (induce_compl_eq G U)
  have hh : Fintype.card ↥(↑U : Set V) = U.card := Fintype.card_coe U
  rw [hc',hh,Nat.choose_two_right] at hc
  have hm := edge_complement_induce_le G U
  have hle : U.card*(U.card-1)/2 ≤ U.card+U.card-1 := by omega
  by_contra h
  have hu : 5 ≤ U.card := by omega
  have hp := Nat.mul_le_mul_left (U.card-1) hu
  rw [Nat.mul_comm (U.card-1) 5,Nat.mul_comm (U.card-1) U.card] at hp
  omega

omit [Fintype V] in
theorem three_needs_two_outside (S : Finset V) (w : V → V)
    (hc : S.card = 3) (ht : Total G S)
    (hw : ∀ v ∈ S, G.Adj (w v) v ∧ ∀ x ∈ S, G.Adj (w v) x → x = v) :
    2 ≤ (S.filter fun v => w v ∉ S).card := by
  classical
  by_cases h : ∃ v ∈ S,w v ∈ S
  · obtain ⟨a,ha,hwa⟩ := h
    let b := w a
    have hb : b ∈ S := hwa
    have hba : G.Adj b a := (hw a ha).1
    have hab := hba.symm
    have hrem : (S \ {a,b}).Nonempty := by
      have hs : ({a,b} : Finset V) ⊆ S := Finset.insert_subset_iff.mpr ⟨ha,Finset.singleton_subset_iff.mpr hb⟩
      have hh := Finset.card_sdiff_add_card_eq_card hs
      rw [Finset.card_pair hab.ne,hc] at hh
      have hCard : (S \ {a,b}).card + 2 = 3 := hh
      exact Finset.card_pos.mp (by omega)
    obtain ⟨c,hc'⟩ := hrem
    obtain ⟨hcS,hcAB⟩ := Finset.mem_sdiff.mp hc'
    have hca : c ≠ a := fun h => hcAB (Finset.mem_insert.mpr (Or.inl h))
    have hcb : c ≠ b := fun h => hcAB (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
    have heq : ({a,b,c} : Finset V) = S := by
      apply Finset.eq_of_subset_of_card_le
      · simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
        exact ⟨ha,hb,hcS⟩
      · rw [hc,Finset.card_insert_of_notMem (by simp [hab.ne,hca.symm]),Finset.card_pair hcb.symm]
    have elems {x : V} (hx : x ∈ S) : x = a ∨ x = b ∨ x = c := by
      rw [← heq] at hx
      simpa using hx
    have hbc : ¬ G.Adj b c := fun h => hca ((hw a ha).2 c hcS h)
    have hca' : G.Adj c a := by
      obtain ⟨x,hx,hcx⟩ := ht c
      rcases elems hx with rfl | rfl | rfl
      · exact hcx
      · exact (hbc hcx.symm).elim
      · exact (G.loopless.irrefl _ hcx).elim
    have hwb : w b ∉ S := by
      intro h
      obtain ⟨hb',huniq⟩ := hw b hb
      rcases elems h with h | h | h
      · rw [h] at huniq
        exact hcb (huniq c hcS hca'.symm)
      · rw [h] at hb'
        exact G.loopless.irrefl _ hb'
      · rw [h] at hb'
        exact hbc hb'.symm
    have hwc : w c ∉ S := by
      intro h
      obtain ⟨hc',huniq⟩ := hw c hcS
      rcases elems h with h | h | h
      · rw [h] at huniq
        exact hcb.symm (huniq b hb hab)
      · rw [h] at hc'
        exact hbc hc'
      · rw [h] at hc'
        exact G.loopless.irrefl _ hc'
    have hsub : ({b,c} : Finset V) ⊆ S.filter (fun v => w v ∉ S) := by
      exact Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨hb,hwb⟩,
        Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hcS,hwc⟩)⟩
    simpa only [Finset.card_pair hcb.symm] using Finset.card_le_card hsub
  · push Not at h
    have he : S.filter (fun v => w v ∉ S) = S := Finset.filter_eq_self.mpr h
    rw [he,hc]
    decide


omit [Fintype V] in
theorem induced_compl_edges_eq (U : Finset V) :
    ECount (G.induce (↑U : Set V))ᶜ = ECount (Gᶜ.induce (↑U : Set V)) := by
  classical
  exact congrArg ECount (induce_compl_eq G U)

theorem four_inside_all_edges (S : Finset V) (hc : S.card = 4)
    (hM : ECount Gᶜ ≤ 4)
    (hdeg : ∀ v ∈ S, ∃! x : V, x ∈ S ∧ G.Adj v x) :
    ECount (G.induce (↑S : Set V)) = 2 ∧
      (∀ {v w : V}, Gᶜ.Adj v w → v ∈ S ∧ w ∈ S) ∧ ECount Gᶜ = 4 := by
  classical
  let K := G.induce (↑S : Set V)
  have cardS : Fintype.card ↥(↑S : Set V) = 4 := (Fintype.card_coe S).trans hc
  have hd (v : ↥(↑S : Set V)) : K.degree v = 1 := by
    apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
    obtain ⟨x,hx,huniq⟩ := hdeg v.val v.property
    exact ⟨⟨x,hx.1⟩,hx.2,fun y hy => Subtype.ext (huniq y.val ⟨y.property,hy⟩)⟩
  have hsum := K.sum_degrees_eq_twice_card_edges
  simp_rw [hd] at hsum
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,cardS] at hsum
  have he : ECount K = 2 := by rw [eCount_eq]; omega
  have hc' := edge_complement_count K
  rw [he,cardS] at hc'
  have hval : (4 : ℕ).choose 2 = 6 := by decide
  rw [hval] at hc'
  have hc' : ECount (Gᶜ.induce (↑S : Set V)) = 4 := by
    have hi := induced_compl_edges_eq G S
    change ECount Kᶜ = _ at hi
    omega
  have hm := edge_complement_induce_le G S
  rw [hc'] at hm
  have e4 : ECount Gᶜ = 4 := by omega
  have hmap := SimpleGraph.map_edgeFinset_induce (G := Gᶜ) (s := (↑S : Set V))
  have hh := congrArg Finset.card hmap
  simp only [Finset.card_map] at hh
  have hm' : (Gᶜ.edgeFinset ∩ (↑S : Set V).toFinset.sym2).card = 4 := by
    have hNum : (Gᶜ.edgeFinset ∩ (↑S : Set V).toFinset.sym2).card =
        ECount (Gᶜ.induce (↑S : Set V)) := by
      convert hh.symm using 1
      · apply congrArg Finset.card
        ext e
        simp
      · unfold ECount
        rw [Set.ncard_eq_toFinset_card']
        apply congrArg Finset.card
        ext e
        simp only [Set.mem_toFinset,SimpleGraph.mem_edgeFinset]
    exact hNum.trans hc'
  have hEq : Gᶜ.edgeFinset ∩ (↑S : Set V).toFinset.sym2 = Gᶜ.edgeFinset :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [← eCount_eq, e4,hm'])
  refine ⟨he,?_,e4⟩
  intro v w ha
  have he' : s(v,w) ∈ Gᶜ.edgeFinset := SimpleGraph.mem_edgeFinset.mpr ha
  have he'' := Finset.mem_inter.mp (hEq.symm ▸ he')
  simpa using he''.2

omit [Fintype V] in
theorem no_independent_triple_in_matched (S : Finset V) (hc : S.card = 4)
    (hdeg : ∀ v ∈ S, ∃! x : V, x ∈ S ∧ G.Adj v x) {a b c : V}
    (ha : a ∈ S) (hb : b ∈ S) (hc' : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : ¬ G.Adj a b) (h2 : ¬ G.Adj a c) (h3 : ¬ G.Adj b c) : False := by
  classical
  let Q : Finset V := {a,b,c}
  have hQ : Q ⊆ S := by simp [Q,Finset.insert_subset_iff,ha,hb,hc']
  have hQc : Q.card = 3 := by
    simp [Q,Finset.card_insert_of_notMem (show a ∉ ({b,c} : Finset V) by simp [hab,hac]),Finset.card_pair hbc]
  have hh : (S \ Q).card + Q.card = S.card := Finset.card_sdiff_add_card_eq_card hQ
  have hres : (S \ Q).card = 1 := by omega
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp hres
  obtain ⟨x,hx,-⟩ := hdeg a ha
  obtain ⟨y,hy,-⟩ := hdeg b hb
  have xQ : x ∉ Q := by
    simp only [Q,Finset.mem_insert,Finset.mem_singleton]
    rintro (rfl | rfl | rfl)
    · exact hx.2.ne rfl
    · exact h1 hx.2
    · exact h2 hx.2
  have yQ : y ∉ Q := by
    simp only [Q,Finset.mem_insert,Finset.mem_singleton]
    rintro (rfl | rfl | rfl)
    · exact h1 hy.2.symm
    · exact hy.2.ne rfl
    · exact h3 hy.2
  have hx' : x ∈ S \ Q := Finset.mem_sdiff.mpr ⟨hx.1,xQ⟩
  have hy' : y ∈ S \ Q := Finset.mem_sdiff.mpr ⟨hy.1,yQ⟩
  rw [hz,Finset.mem_singleton] at hx' hy'
  have hzs : z ∈ S := hx' ▸ hx.1
  exact hab ((hdeg z hzs).unique ⟨ha,hx'.symm ▸ hx.2.symm⟩ ⟨hb,hy'.symm ▸ hy.2.symm⟩)

theorem tree_four_excludes_match (S U : Finset V) (hc : S.card = 4)
    (hu : U.card = 4) (ht : (G.induce (↑U : Set V)).IsTree)
    (hM : ECount Gᶜ ≤ 4)
    (hdeg : ∀ v ∈ S, ∃! x : V, x ∈ S ∧ G.Adj v x) : False := by
  classical
  obtain ⟨hE,hS,_⟩ := four_inside_all_edges G S hc hM hdeg
  have hp (v w : V) (hv : v ∉ S) (hne : v ≠ w) : G.Adj v w := by
    by_contra h
    exact hv (hS (show Gᶜ.Adj v w from ⟨hne,h⟩)).1
  by_cases hsub : U ⊆ S
  · have hUS : U = S := Finset.eq_of_subset_of_card_le hsub (by omega)
    subst U
    have he := ht.card_edgeFinset
    have hfc : Fintype.card ↥(↑S : Set V) = 4 := (Fintype.card_coe S).trans hc
    have he' : ECount (G.induce (↑S : Set V)) + 1 = 4 := by
      simpa only [eCount_eq,hfc] using he
    omega
  rw [Finset.not_subset] at hsub
  obtain ⟨v,hv,hvS⟩ := hsub
  obtain ⟨a,b,c,hab,hac,hbc,hq⟩ :=
    Finset.card_eq_three.mp (show (U.erase v).card = 3 from by
      have := Finset.card_erase_add_one hv
      omega)
  have ha : a ∈ U.erase v := hq.symm ▸ (by simp)
  have hb : b ∈ U.erase v := hq.symm ▸ (by simp)
  have hc' : c ∈ U.erase v := hq.symm ▸ (by simp)
  have not_edge (x y : V) (hx : x ∈ U.erase v) (hy : y ∈ U.erase v) :
      ¬ G.Adj x y := by
    intro hxy
    let a' : ↥(↑U : Set V) := ⟨v,hv⟩
    let b' : ↥(↑U : Set V) := ⟨x,Finset.mem_of_mem_erase hx⟩
    let c' : ↥(↑U : Set V) := ⟨y,Finset.mem_of_mem_erase hy⟩
    have h1 : (G.induce (↑U : Set V)).Adj a' b' := hp v x hvS (Finset.mem_erase.mp hx).1.symm
    have h2 : (G.induce (↑U : Set V)).Adj a' c' := hp v y hvS (Finset.mem_erase.mp hy).1.symm
    have h3 : (G.induce (↑U : Set V)).Adj b' c' := hxy
    exact (ht.isAcyclic.cliqueFree (by decide : 3 ≤ 3)) ({a',b',c'} : Finset _) (SimpleGraph.is3Clique_triple_iff.mpr ⟨h1,h2,h3⟩)
  have h1 := not_edge a b ha hb
  have h2 := not_edge a c ha hc'
  have h3 := not_edge b c hb hc'
  obtain ⟨haS,hbS⟩ := hS (show Gᶜ.Adj a b from ⟨hab,h1⟩)
  have hcS := (hS (show Gᶜ.Adj a c from ⟨hac,h2⟩)).2
  exact no_independent_triple_in_matched G S hc hdeg haS hbS hcS hab hac hbc h1 h2 h3


/-- Graffiti.pc #317, with the hypothesis on tree number written as a witness. -/
theorem graffiti_pc_317 (_hG : G.Connected) (hn : 1 < Fintype.card V)
    (hTree : ∃ U : Finset V, (G.induce (↑U : Set V)).IsTree ∧ ECount Gᶜ ≤ U.card) :
    WellTotal G := by
  classical
  obtain ⟨U,hU,hMU⟩ := hTree
  obtain ⟨hu4,hm4⟩ := induced_tree_small G U hU hMU
  intro S hS T hT
  have card_min (A : Finset V) (hA : Total G A) : 2 ≤ A.card := by
    obtain ⟨x⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨y,hy,_⟩ := hA x
    obtain ⟨z,hz,hyz⟩ := hA y
    have hsub : ({y,z} : Finset V) ⊆ A := Finset.insert_subset_iff.mpr ⟨hy,Finset.singleton_subset_iff.mpr hz⟩
    simpa only [Finset.card_pair hyz.ne] using Finset.card_le_card hsub
  have hs2 := card_min S hS.1
  have ht2 := card_min T hT
  by_contra hcontra
  have hs3 : 3 ≤ S.card := by omega
  let w (v : V) := if hv : v ∈ S then Classical.choose (has_private G hS hv) else v
  have hw (v : V) (hv : v ∈ S) :
      G.Adj (w v) v ∧ ∀ x ∈ S, G.Adj (w v) x → x = v := by
    simpa only [w,dite_eq_left hv] using Classical.choose_spec (has_private G hS hv)
  let B := S.filter fun v => w v ∉ S
  have hcount : S.card*(S.card-2)+S.card*B.card ≤ 2*ECount Gᶜ :=
    private_edge_budget G S w hs2 hw
  have hs4 : S.card ≤ 4 := by
    by_contra h
    have hlo := Nat.mul_le_mul (show 5 ≤ S.card by omega) (show 3 ≤ S.card-2 by omega)
    omega
  have hs4' : S.card = 4 := by
    by_contra h
    have hs3' : S.card = 3 := by omega
    have hb : 2 ≤ B.card := three_needs_two_outside G S w hs3' hS.1 hw
    rw [hs3'] at hcount
    omega
  rw [hs4'] at hcount
  have hb0 : B.card = 0 := by omega
  have hM4 : ECount Gᶜ = 4 := by omega
  have hU4 : U.card = 4 := by omega
  have wb (v : V) (hv : v ∈ S) : w v ∈ S := by
    by_contra h
    have hh : v ∈ B := Finset.mem_filter.mpr ⟨hv,h⟩
    rw [Finset.card_eq_zero.mp hb0] at hh
    exact Finset.notMem_empty _ hh
  have inj : Set.InjOn w (↑S : Set V) := by
    intro x hx y hy hxy
    exact ((hw x hx).2 y hy (hxy.symm ▸ (hw y hy).1)).symm
  have wi : S.image w = S := Finset.eq_of_subset_of_card_le
    (fun x hx => by obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx; exact wb v hv)
    (by rw [Finset.card_image_of_injOn inj])
  have hnbr (v : V) (hv : v ∈ S) : ∃! x : V,x ∈ S ∧ G.Adj v x := by
    have hv' : v ∈ S.image w := wi.symm ▸ hv
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv'
    exact ⟨x,⟨hx,(hw x hx).1⟩,fun y hy => (hw x hx).2 y hy.1 hy.2⟩
  exact tree_four_excludes_match G S U hs4' hU4 hU hm4 hnbr


/-- The order of a largest induced tree (zero by convention when there is none). -/
def TreeNumber : ℕ :=
  (Finset.univ.powerset.filter fun U : Finset V => (G.induce (↑U : Set V)).IsTree).sup Finset.card

theorem graffiti_pc_317_treeNumber (hG : G.Connected) (hn : 1 < Fintype.card V)
    (h : ECount Gᶜ ≤ TreeNumber G) :
    WellTotal G := by
  classical
  let F := Finset.univ.powerset.filter fun U : Finset V => (G.induce (↑U : Set V)).IsTree
  obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hF : F.Nonempty := by
    let z : Finset V := {v}
    have : Nonempty ↥(↑z : Set V) := ⟨⟨v,by simp [z]⟩⟩
    have : Subsingleton ↥(↑z : Set V) :=
      ⟨fun a b => Subtype.ext ((show a.val = v by simpa [z] using a.property).trans
        (show b.val = v by simpa [z] using b.property).symm)⟩
    exact ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      SimpleGraph.IsTree.of_subsingleton⟩⟩
  obtain ⟨U,hU,hc⟩ := Finset.exists_mem_eq_sup F hF Finset.card
  change ECount Gᶜ ≤ F.sup Finset.card at h
  exact graffiti_pc_317 G hG hn ⟨U,(Finset.mem_filter.mp hU).2,hc ▸ h⟩

#print axioms graffiti_pc_317_treeNumber

#print axioms graffiti_pc_317

#print axioms tree_four_excludes_match
#print axioms induced_tree_small
#print axioms three_needs_two_outside
#print axioms private_edge_budget
end
end WOW317

