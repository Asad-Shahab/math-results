import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
set_option linter.unusedSectionVars false

namespace Graffiti324Unbarred

variable {V : Type*} [DecidableEq V]

def TD (G : SimpleGraph V) (s : Finset V) : Prop :=
  ∀ w, ∃ u ∈ s, G.Adj w u

def MinTD (G : SimpleGraph V) (s : Finset V) : Prop :=
  TD G s ∧ ∀ t : Finset V, t ⊆ s → TD G t → t = s

/-- Each component class of the complement has a vertex adjacent there to
every other vertex, and consequently cannot internally totally dominate. -/
theorem minimal_TD_pair_of_classes {K : Type*} (c : V → K) (H : SimpleGraph V)
    (hwithin : ∀ u v, H.Adj u v → c u = c v)
    (hcenter : ∀ x, ∃ z, c z = c x ∧ ∀ u, c u = c x → u ≠ z → H.Adj z u)
    (S : Finset V) (hS : S.Nonempty) (hs : MinTD Hᶜ S) : S.card = 2 := by
  classical
  obtain ⟨x,hx⟩ := hS
  obtain ⟨z,hz,hzu⟩ := hcenter x
  obtain ⟨y,hy,hyadj⟩ := hs.1 z
  have hxy : c x ≠ c y := by
    intro he
    have hn : y ≠ z := hyadj.1.symm
    exact hyadj.2 (hzu y he.symm hn)
  have htd : TD Hᶜ ({x,y} : Finset V) := by
    intro w
    by_cases hw : c w = c x
    · refine ⟨y, by simp, ⟨?_,?_⟩⟩
      · intro he
        exact hxy (hw.symm.trans (congrArg c he))
      · intro he
        exact hxy (hw.symm.trans (hwithin w y he))
    · refine ⟨x, by simp, ⟨?_,?_⟩⟩
      · exact fun h => hw (congrArg c h)
      · exact fun h => hw (hwithin w x h)
  have hsub : ({x,y} : Finset V) ⊆ S := by
    intro w hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact hx
    · exact hy
  rw [← hs.2 _ hsub htd, Finset.card_pair_eq_two_iff]
  exact fun h => hxy (congrArg c h)

#print axioms minimal_TD_pair_of_classes

variable [Fintype V]

noncomputable def nf (H : SimpleGraph V) (v : V) : Finset V := by
  classical exact Finset.univ.filter (H.Adj v)

omit [DecidableEq V] in
@[simp] theorem mem_nf (H : SimpleGraph V) (v w : V) : w ∈ nf H v ↔ H.Adj v w := by
  classical simp [nf]

/-- Saturated maximum-degree vertices enclose their entire component. -/
theorem neighborhood_closed (H : SimpleGraph V) (v : V)
    (h : ∀ y, H.Adj v y → ((nf H v) ∪ nf H y).card ≤ (nf H v).card+1)
    {u w : V} (hu : H.Adj v u) (hw : H.Adj u w) :
    w ∈ insert v (nf H v) := by
  classical
  have ih : insert v (nf H v) ⊆ nf H v ∪ nf H u := by
    intro z hz
    rw [Finset.mem_insert] at hz
    rcases hz with heq | hz
    · subst z
      exact Finset.mem_union_right _ ((mem_nf H u v).mpr hu.symm)
    · exact Finset.mem_union_left _ hz
  have hne : v ∉ nf H v := by simp
  have hc : (insert v (nf H v)).card = (nf H v).card+1 := Finset.card_insert_of_notMem hne
  have he : insert v (nf H v) = nf H v ∪ nf H u :=
    Finset.eq_of_subset_of_card_le ih (by rw [hc]; exact h u hu)
  rw [he]
  exact Finset.mem_union_right _ ((mem_nf H u w).mpr hw)

#print axioms neighborhood_closed


/-- Closed blocks with an internal universal vertex suffice; no quotient is needed. -/
def CenteredBlocks (H : SimpleGraph V) : Prop :=
  ∀ x, ∃ B : Set V, x ∈ B ∧
    (∀ u ∈ B, ∀ v, H.Adj u v → v ∈ B) ∧
    (∃ z ∈ B, ∀ u ∈ B, u ≠ z → H.Adj z u)

theorem minimal_TD_pair_of_blocks (H : SimpleGraph V)
    (hblock : CenteredBlocks H) (S : Finset V) (hS : S.Nonempty)
    (hs : MinTD Hᶜ S) : S.card = 2 := by
  classical
  obtain ⟨x,hx⟩ := hS
  obtain ⟨B,hxB,hcl,z,hz,hzu⟩ := hblock x
  obtain ⟨y,hy,hyadj⟩ := hs.1 z
  have hyB : y ∉ B := fun hyB => hyadj.2 (hzu y hyB hyadj.1.symm)
  have htd : TD Hᶜ ({x,y} : Finset V) := by
    intro w
    by_cases hw : w ∈ B
    · refine ⟨y, by simp, ⟨?_, ?_⟩⟩
      · exact fun eq => hyB (eq ▸ hw)
      · exact fun he => hyB (hcl w hw y he)
    · refine ⟨x, by simp, ⟨?_, ?_⟩⟩
      · exact fun eq => hw (eq.symm ▸ hxB)
      · exact fun he => hw (hcl x hxB w he.symm)
  have hsub : ({x,y} : Finset V) ⊆ S := by
    intro w hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact hx
    · exact hy
  rw [← hs.2 _ hsub htd, Finset.card_pair_eq_two_iff]
  exact fun h => hyB (h ▸ hxB)

theorem isolated_block (H : SimpleGraph V) {x : V} (h : ∀ y, ¬ H.Adj x y) :
    ∃ B : Set V, x ∈ B ∧
    (∀ u ∈ B, ∀ v, H.Adj u v → v ∈ B) ∧
    (∃ z ∈ B, ∀ u ∈ B, u ≠ z → H.Adj z u) := by
  refine ⟨{x}, by simp, ?_, x, by simp, ?_⟩
  · intro u hu v huv
    simp only [Set.mem_singleton_iff] at hu
    subst u
    exact False.elim (h v huv)
  · intro u hu hune
    exact False.elim (hune hu)

#print axioms minimal_TD_pair_of_blocks

end Graffiti324Unbarred






set_option linter.unusedSectionVars false
set_option linter.unusedSectionVars false
open scoped BigOperators
open Finset
namespace Graffiti324Count

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def nbors (H : SimpleGraph V) (v : V) : Finset V := by
  classical exact univ.filter (H.Adj v)

noncomputable def arcs (H : SimpleGraph V) (Q L : Finset V) : Nat := by
  classical exact ∑ u ∈ Q, ∑ v ∈ L, if H.Adj u v then 1 else 0

noncomputable def missing (H : SimpleGraph V) (Q : Finset V) : Nat := by
  classical exact ∑ u ∈ Q, ∑ v ∈ Q, if u ≠ v ∧ ¬ H.Adj u v then 1 else 0

theorem arcs_flip (H : SimpleGraph V) (Q L : Finset V) :
    arcs H Q L = arcs H L Q := by
  classical
  unfold arcs
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v hv
  apply Finset.sum_congr rfl
  intro u hu
  rw [show H.Adj u v ↔ H.Adj v u from ⟨fun h => h.symm,fun h => h.symm⟩]

theorem arcs_add (H : SimpleGraph V) (Q R S : Finset V) (h : Disjoint R S) :
    arcs H Q (R ∪ S) = arcs H Q R + arcs H Q S := by
  classical
  unfold arcs
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u hu
  exact Finset.sum_union h

theorem arcs_deg (H : SimpleGraph V) (Q : Finset V) :
    arcs H Q univ = ∑ u ∈ Q, (nbors H u).card := by
  classical simp [arcs,nbors]

theorem arcs_missing (H : SimpleGraph V) (Q : Finset V) :
    arcs H Q Q + missing H Q = Q.card * (Q.card-1) := by
  classical
  unfold arcs missing
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ u ∈ Q, (Q.erase u).card := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [← Finset.sum_add_distrib]
      rw [show Q.erase u = Q.filter (fun v => u ≠ v) by
        ext v; simp [ne_comm, and_comm]]
      trans (∑ v ∈ Q, if u ≠ v then (1:Nat) else 0)
      swap
      · exact Finset.sum_boole (R := Nat) (fun v => u ≠ v) Q
      apply Finset.sum_congr rfl
      intro v hv
      by_cases h : H.Adj u v
      · have hne : u ≠ v := h.ne
        simp [h,hne]
      · simp [h]
    _ = _ := by
                calc
                  _ = ∑ _u ∈ Q, (Q.card-1) := Finset.sum_congr rfl (fun u hu =>
                    Finset.card_erase_of_mem hu)
                  _ = _ := by simp

theorem arcs_card_summary (H : SimpleGraph V) (Q : Finset V) :
    (∑ u ∈ Q, (nbors H u).card) + missing H Q =
      Q.card * (Q.card-1) + arcs H Q (univ \ Q) := by
  classical
  have hu : Q ∪ (univ \ Q) = (univ : Finset V) := by ext x; simp
  have hd : Disjoint Q (univ \ Q) := Finset.disjoint_sdiff
  have h1 := arcs_add H Q Q (univ \ Q) hd
  rw [hu,arcs_deg] at h1
  have h2 := arcs_missing H Q
  omega

theorem arcs_le_deg (H : SimpleGraph V) (Q L : Finset V) :
    arcs H Q L ≤ ∑ u ∈ Q, (nbors H u).card := by
  classical
  have hz : Disjoint L (univ \ L) := Finset.disjoint_sdiff
  have hu : L ∪ (univ \ L) = (univ : Finset V) := by ext x; simp
  have h := arcs_add H Q L (univ \ L) hz
  rw [hu,arcs_deg] at h
  omega

theorem arcs_eq_deg_implies_no_internal (H : SimpleGraph V) (Q : Finset V)
    (h : arcs H Q (univ \ Q) = ∑ u ∈ Q, (nbors H u).card)
    {u v : V} (hu : u ∈ Q) (hv : v ∈ Q) : ¬ H.Adj u v := by
  classical
  intro ha
  have hz : Disjoint (univ \ Q) Q := Finset.disjoint_sdiff.symm
  have hu' : (univ \ Q) ∪ Q = (univ : Finset V) := by ext x; simp
  have hsum := arcs_add H Q (univ \ Q) Q hz
  rw [hu',arcs_deg,←h] at hsum
  have hz' : arcs H Q Q = 0 := by omega
  have hin : 1 ≤ arcs H Q Q := by
    unfold arcs
    calc
      1 = (if H.Adj u v then 1 else 0) := by simp [ha]
      _ ≤ (∑ w ∈ Q, if H.Adj u w then 1 else 0) :=
        Finset.single_le_sum (f := fun w => if H.Adj u w then (1:Nat) else 0)
          (fun _ _ => Nat.zero_le _) hv
      _ ≤ _ := Finset.single_le_sum (f := fun s => ∑ w ∈ Q,
          if H.Adj s w then (1:Nat) else 0) (fun _ _ => Nat.zero_le _) hu
  omega

#print axioms arcs_card_summary
#print axioms arcs_eq_deg_implies_no_internal

noncomputable def missRow (H : SimpleGraph V) (Q : Finset V) (x : V) : Nat := by
  classical exact ∑ y ∈ Q, if x ≠ y ∧ ¬ H.Adj x y then 1 else 0

theorem missRow_pos (H : SimpleGraph V) {Q : Finset V} {x y : V}
    (hy : y ∈ Q) (hne : x ≠ y) (hn : ¬ H.Adj x y) : 0 < missRow H Q x := by
  classical
  have hs := Finset.single_le_sum (s := Q)
    (f := fun y => if x ≠ y ∧ ¬ H.Adj x y then (1:Nat) else 0)
      (fun _ _ => Nat.zero_le _) hy
  simpa [missRow, hne, hn, Nat.succ_le_iff] using hs

theorem missing_zero_clique (H : SimpleGraph V) (Q : Finset V)
    (hz : missing H Q = 0) {u v : V} (hu : u ∈ Q) (hv : v ∈ Q)
    (hne : u ≠ v) : H.Adj u v := by
  classical
  by_contra hn
  have hp := missRow_pos H hv hne hn
  have hs := Finset.single_le_sum (s := Q) (f := missRow H Q)
    (fun _ _ => Nat.zero_le _) hu
  change missRow H Q u ≤ missing H Q at hs
  omega

theorem has_universal_of_missing_lt_card (H : SimpleGraph V) (Q : Finset V)
    (h : missing H Q < Q.card) :
    ∃ u ∈ Q, ∀ v ∈ Q, u ≠ v → H.Adj u v := by
  classical
  by_contra! hn
  have hs := Finset.sum_le_sum (s := Q) (f := fun _ => (1:Nat)) (g := missRow H Q)
    (fun u hu => by
      obtain ⟨v,hv,hne,ha⟩ := hn u hu
      exact Nat.succ_le_of_lt (missRow_pos H hv hne ha))
  change (∑ _u ∈ Q, (1:Nat)) ≤ missing H Q at hs
  simp at hs
  omega

theorem saturated_block_closed (H : SimpleGraph V) (Q : Finset V) {z : V}
    (hz : z ∈ Q) (hq : 2 ≤ Q.card)
    (huniv : ∀ u ∈ Q, z ≠ u → H.Adj z u)
    (hM : ∀ u v, H.Adj u v → (nbors H u ∪ nbors H v).card ≤ Q.card) :
    ∀ u ∈ Q, ∀ v, H.Adj u v → v ∈ Q := by
  classical
  intro u hu v huv
  have exclude : ∀ x ∈ Q, z ≠ x → (nbors H z ∪ nbors H x) ⊆ Q := by
    intro x hx hne
    have he := huniv x hx hne
    apply Finset.Subset.trans _ (show Q ⊆ Q from fun _ h => h)
    suffices hEq : Q = nbors H z ∪ nbors H x by exact fun w hw => hEq.symm ▸ hw
    apply Finset.eq_of_subset_of_card_le _ (hM _ _ he)
    intro w hw
    by_cases h : z = w
    · subst w
      exact Finset.mem_union_right _ (by simpa [nbors] using he.symm)
    · exact Finset.mem_union_left _ (by simpa [nbors] using huniv w hw h)
  by_cases hne : z = u
  · have hnc : (Q.erase z).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem hz]
      omega
    obtain ⟨x,hx⟩ := hnc
    have hxs : x ∈ Q := (Finset.mem_erase.mp hx).2
    have hne' : z ≠ x := (Finset.mem_erase.mp hx).1.symm
    exact exclude x hxs hne' (Finset.mem_union_left _ (by simpa [nbors,hne] using huv))
  · exact exclude u hu hne (Finset.mem_union_right _ (by simpa [nbors] using huv))

#print axioms has_universal_of_missing_lt_card
#print axioms saturated_block_closed

end Graffiti324Count




namespace Graffiti324Count
open Graffiti324Unbarred
open scoped BigOperators
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem nbors_mem (H : SimpleGraph V) (x y : V) : y ∈ nbors H x ↔ H.Adj x y := by
  classical simp [nbors]

theorem sum_two_lower (f : V → Nat) {Q : Finset V} {a b : V}
    (ha : a ∈ Q) (hb : b ∈ Q) (hne : a ≠ b) : f a + f b ≤ ∑ u ∈ Q, f u := by
  classical
  have hb' : b ∈ Q.erase a := Finset.mem_erase.mpr ⟨hne.symm,hb⟩
  have hh := Finset.single_le_sum (s := Q.erase a) (f := f) (fun _ _ => Nat.zero_le _) hb'
  have he := Finset.sum_erase_add Q f ha
  omega

theorem outside_sparse (H : SimpleGraph V) (Q : Finset V)
    (hclosed : ∀ u ∈ Q, ∀ v, H.Adj u v → v ∈ Q)
    (hsmall : (∑ u ∈ univ \ Q, (nbors H u).card) ≤ 2) :
    ∀ x ∉ Q, ∃ B : Set V, x ∈ B ∧
      (∀ u ∈ B, ∀ v, H.Adj u v → v ∈ B) ∧
      (∃ z ∈ B, ∀ u ∈ B, u ≠ z → H.Adj z u) := by
  classical
  intro x hx
  have atMostOne : ∀ a b c : V, a ∉ Q → H.Adj a b → H.Adj a c → b = c := by
    intro a b c ha hab hac
    by_contra hne
    have hb : b ∉ Q := fun hh => ha (hclosed b hh a hab.symm)
    have h2 : ({b,c} : Finset V) ⊆ nbors H a := by
      intro w hw
      simp only [Finset.mem_insert,Finset.mem_singleton] at hw
      rcases hw with he | he
      · subst w; exact (nbors_mem H a b).mpr hab
      · subst w; exact (nbors_mem H a c).mpr hac
    have hfirst := Finset.card_le_card h2
    rw [(Finset.card_pair_eq_two_iff).mpr hne] at hfirst
    have h1 : 1 ≤ (nbors H b).card := Finset.card_pos.mpr ⟨a,(nbors_mem H b a).mpr hab.symm⟩
    have he := sum_two_lower (fun u => (nbors H u).card)
      (Q := univ \ Q) (a := a) (b := b) (by simp [ha]) (by simp [hb]) hab.ne
    omega
  by_cases hg : ∃ y, H.Adj x y
  · obtain ⟨y,hxy⟩ := hg
    have hy : y ∉ Q := fun hh => hx (hclosed y hh x hxy.symm)
    refine ⟨{x,y}, by simp,?_,x,by simp,?_⟩
    · intro a ha b hab
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha ⊢
      rcases ha with he | he
      · subst a; exact Or.inr (atMostOne x b y hx hab hxy)
      · subst a; exact Or.inl (atMostOne y b x hy hab hxy.symm)
    · intro a ha hn
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
      rcases ha with h | rfl
      · contradiction
      · exact hxy
  · exact isolated_block H (fun z hz => hg ⟨z,hz⟩)

theorem high_plus_one_blocks (H : SimpleGraph V) (Q : Finset V)
    (hQ : 3 ≤ Q.card)
    (hM : ∀ u v, H.Adj u v → (nbors H u ∪ nbors H v).card ≤ Q.card)
    (hsmall : (∑ u ∈ univ \ Q, (nbors H u).card) ≤ 2)
    (hcount : Q.card * (Q.card-1) + (∑ u ∈ univ \ Q, (nbors H u).card) ≤
      (∑ u ∈ Q, (nbors H u).card) + 2) :
    CenteredBlocks H := by
  classical
  have hs := arcs_card_summary H Q
  have ht := arcs_le_deg H (univ \ Q) Q
  rw [arcs_flip] at ht
  have hmiss : missing H Q ≤ 2 := by omega
  obtain ⟨z,hz,hu⟩ := has_universal_of_missing_lt_card H Q (by omega)
  have hclosed := saturated_block_closed H Q hz (by omega) hu hM
  intro x
  by_cases hx : x ∈ Q
  · exact ⟨↑Q,hx,hclosed, z,hz,fun u hm hne => hu u hm hne.symm⟩
  · exact outside_sparse H Q hclosed hsmall x hx

#print axioms high_plus_one_blocks
end Graffiti324Count



namespace Graffiti324Count
open Graffiti324Unbarred
open scoped BigOperators
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem high_equal_blocks (H : SimpleGraph V) (Q : Finset V)
    (hQ : 1 ≤ Q.card)
    (hD : ∀ u, (nbors H u).card ≤ Q.card)
    (hM : ∀ u v, H.Adj u v → (nbors H u ∪ nbors H v).card ≤ Q.card+1)
    (hcount : (∑ u ∈ Q, (nbors H u).card) = Q.card * (Q.card-1) +
      (∑ u ∈ univ \ Q, (nbors H u).card)) :
    CenteredBlocks H := by
  classical
  have hs := arcs_card_summary H Q
  have ht := arcs_le_deg H (univ \ Q) Q
  rw [arcs_flip] at ht
  have hmiss : missing H Q = 0 := by omega
  have hcut : arcs H (univ \ Q) Q = ∑ u ∈ univ \ Q, (nbors H u).card := by
    rw [arcs_flip]; omega
  have hnolow : ∀ u ∉ Q, ∀ v ∉ Q, ¬ H.Adj u v := by
    intro u hu v hv
    have he : (univ \ (univ \ Q)) = Q := by ext x; simp
    exact arcs_eq_deg_implies_no_internal H (univ \ Q) (he.symm ▸ hcut)
      (by simp [hu]) (by simp [hv])
  have hclique {u v : V} (hu : u ∈ Q) (hv : v ∈ Q) (hne : u ≠ v) : H.Adj u v := missing_zero_clique H Q hmiss hu hv hne
  have lowUnique : ∀ a b : V, a ∉ Q → b ∉ Q → (∃ x ∈ Q, H.Adj x a) →
      (∃ x ∈ Q, H.Adj x b) → a = b := by
    intro a b ha hb hA hB
    by_contra hne
    obtain ⟨x,hx,hxa⟩ := hA
    obtain ⟨y,hy,hyb⟩ := hB
    have hne_ba : b ≠ a := fun he => hne he.symm
    have hba : b ∉ insert a Q := by simp [hb,hne_ba]
    by_cases ee : x = y
    · subst y
      have ht : insert b (insert a (Q.erase x)) ⊆ nbors H x := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_erase] at hw
        rcases hw with rfl | rfl | ⟨h1,h2⟩
        · exact (nbors_mem H x _).mpr hyb
        · exact (nbors_mem H x _).mpr hxa
        · exact (nbors_mem H x _).mpr (hclique hx h2 h1.symm)
      have hc := Finset.card_le_card ht
      have hh1 : a ∉ Q.erase x := by simp [ha]
      have hh2 : b ∉ insert a (Q.erase x) := by simp [hne_ba,hb]
      rw [Finset.card_insert_of_notMem hh2,Finset.card_insert_of_notMem hh1,
        Finset.card_erase_of_mem hx] at hc
      have := hD x
      omega
    · have hxy := hclique hx hy ee
      have ht : insert b (insert a Q) ⊆ nbors H x ∪ nbors H y := by
        intro w hw
        simp only [Finset.mem_insert] at hw
        rcases hw with rfl | rfl | hw
        · exact Finset.mem_union_right _ ((nbors_mem H y _).mpr hyb)
        · exact Finset.mem_union_left _ ((nbors_mem H x _).mpr hxa)
        · by_cases ex : x = w
          · subst w
            exact Finset.mem_union_right _ ((nbors_mem H y x).mpr hxy.symm)
          · exact Finset.mem_union_left _ ((nbors_mem H x w).mpr (hclique hx hw ex))
      have hc := Finset.card_le_card ht
      rw [Finset.card_insert_of_notMem hba,Finset.card_insert_of_notMem ha] at hc
      have := hM x y hxy
      omega
  by_cases existsLow : ∃ a, a ∉ Q ∧ ∃ x ∈ Q, H.Adj x a
  · obtain ⟨a,ha,z,hz,hza⟩ := existsLow
    let B : Set V := ↑(insert a Q)
    have Hcl : ∀ u ∈ B, ∀ v, H.Adj u v → v ∈ B := by
      intro u hu v huv
      change u ∈ insert a Q at hu
      change v ∈ insert a Q
      by_cases hv : v ∈ Q
      · exact Finset.mem_insert_of_mem hv
      rcases Finset.mem_insert.mp hu with e | hu
      · subst u; exact False.elim (hnolow a ha v hv huv)
      · exact (by
          have he := lowUnique v a hv ha ⟨u,hu,huv⟩ ⟨z,hz,hza⟩
          simp [he])
    have Hctr : ∃ x ∈ B, ∀ u ∈ B, u ≠ x → H.Adj x u := by
      refine ⟨z,Finset.mem_insert_of_mem hz,?_⟩
      intro u hu hn
      change u ∈ insert a Q at hu
      rcases Finset.mem_insert.mp hu with e | hu
      · subst u; exact hza
      · exact hclique hz hu hn.symm
    intro x
    by_cases hx : x ∈ B
    · exact ⟨B,hx,Hcl,Hctr⟩
    · apply isolated_block H
      intro y hxy
      by_cases hy : y ∈ B
      · exact hx (Hcl y hy x hxy.symm)
      · exact hnolow x (fun hq => hx (Finset.mem_insert_of_mem hq)) y
          (fun hq => hy (Finset.mem_insert_of_mem hq)) hxy
  · have hclosed : ∀ u ∈ Q, ∀ v, H.Adj u v → v ∈ Q := by
      intro u hu v huv
      by_contra hv
      exact existsLow ⟨v,hv,u,hu,huv⟩
    intro x
    by_cases hx : x ∈ Q
    · exact ⟨↑Q,hx,hclosed,x,hx,fun u hu hne => hclique hx hu hne.symm⟩
    · apply isolated_block H
      intro y hxy
      by_cases hy : y ∈ Q
      · exact hx (hclosed y hy x hxy.symm)
      · exact hnolow x hx y hy hxy

#print axioms high_equal_blocks
end Graffiti324Count


namespace Graffiti324Count
open Graffiti324Unbarred
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem closed_nbors (H : SimpleGraph V) (z : V)
    (h : ∀ u, H.Adj z u → (nbors H z ∪ nbors H u).card ≤ (nbors H z).card+1) :
    ∀ u ∈ insert z (nbors H z), ∀ v, H.Adj u v → v ∈ insert z (nbors H z) := by
  classical
  intro u hu v huv
  rcases Finset.mem_insert.mp hu with hh | hh
  · subst u; exact mem_insert_of_mem ((nbors_mem H z v).mpr huv)
  · have hu' := (nbors_mem H z u).mp hh
    apply Graffiti324Unbarred.neighborhood_closed H z _ hu' huv
    intro y hy
    simpa [Graffiti324Unbarred.nf, nbors] using h y hy

theorem small_union_blocks (H : SimpleGraph V)
    (hM : ∀ u v, H.Adj u v → (nbors H u ∪ nbors H v).card ≤ 3) :
    CenteredBlocks H := by
  classical
  have hd : ∀ u, (nbors H u).card ≤ 2 := by
    intro u
    by_cases h : ∃ v, H.Adj u v
    · obtain ⟨v,hv⟩ := h
      have hs : insert u (nbors H u) ⊆ nbors H u ∪ nbors H v := by
        intro w hw
        rcases Finset.mem_insert.mp hw with eq | hin
        · subst w; exact Finset.mem_union_right _ ((nbors_mem H v u).mpr hv.symm)
        · exact Finset.mem_union_left _ hin
      have hcc := Finset.card_le_card hs
      have hn : u ∉ nbors H u := by simp [nbors_mem]
      rw [Finset.card_insert_of_notMem hn] at hcc
      have hh := hM u v hv
      omega
    · have hc : nbors H u = ∅ := by
        ext w; simp [nbors_mem]; exact fun hh => h ⟨w,hh⟩
      simp [hc]
  have build (z x : V) (hz : (nbors H z).card = 2)
      (hx : x ∈ insert z (nbors H z)) :
      ∃ B : Set V, x ∈ B ∧
        (∀ u ∈ B, ∀ v, H.Adj u v → v ∈ B) ∧
        (∃ a ∈ B, ∀ u ∈ B, u ≠ a → H.Adj a u) := by
    refine ⟨↑(insert z (nbors H z)), hx, ?_, z, Finset.mem_insert_self _ _, ?_⟩
    · exact closed_nbors H z (fun u hu => by rw [hz]; exact hM _ _ hu)
    · intro u hu hn
      change u ∈ insert z (nbors H z) at hu
      exact (nbors_mem H z u).mp ((Finset.mem_insert.mp hu).resolve_left hn)
  intro x
  by_cases hx2 : (nbors H x).card = 2
  · exact build x x hx2 (Finset.mem_insert_self ..)
  by_cases hh : ∃ y, H.Adj x y
  · obtain ⟨y,hxy⟩ := hh
    by_cases hy2 : (nbors H y).card = 2
    · exact build y x hy2 (Finset.mem_insert_of_mem ((nbors_mem H y x).mpr hxy.symm))
    have hx1 : (nbors H x).card ≤ 1 := by have := hd x; omega
    have hy1 : (nbors H y).card ≤ 1 := by have := hd y; omega
    have uniq (a b c : V) (hA : (nbors H a).card ≤ 1)
        (hab : H.Adj a b) (hac : H.Adj a c) : b = c := by
      by_contra! hne
      have hsub : ({b,c} : Finset V) ⊆ nbors H a := by
        intro w hw
        simp only [Finset.mem_insert,Finset.mem_singleton] at hw
        rcases hw with he | he
        · subst w; exact (nbors_mem H a b).mpr hab
        · subst w; exact (nbors_mem H a c).mpr hac
      have hc := Finset.card_le_card hsub
      rw [Finset.card_pair_eq_two_iff.mpr hne] at hc
      omega
    refine ⟨{x,y},by simp,?_,x,by simp,?_⟩
    · intro u hu v huv
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu ⊢
      rcases hu with he | he
      · subst u; exact Or.inr (uniq _ _ _ hx1 huv hxy)
      · subst u; exact Or.inl (uniq _ _ _ hy1 huv hxy.symm)
    · intro u hu hne
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu
      have he := hu.resolve_left hne
      subst u
      exact hxy
  · exact isolated_block H (fun z hz => hh ⟨z,hz⟩)

#print axioms small_union_blocks
end Graffiti324Count


