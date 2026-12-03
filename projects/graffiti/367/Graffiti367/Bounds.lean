import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Graffiti367
open SimpleGraph Finset
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

def Total (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v, ∃ w ∈ S, G.Adj v w

def verticesOfDegree (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Finset V :=
  univ.filter (fun v => G.degree v = k)

def distinctDegrees (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ((univ : Finset V).image (fun v => G.degree v)).card

def count (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (v : V) : ℕ :=
  (A.filter (G.Adj v)).card

lemma count_split (S : Finset V) (v : V) :
    count G S v + count G (univ \ S) v = G.degree v := by
  have e₁ : (G.neighborFinset v).filter (· ∈ S) = S.filter (G.Adj v) := by
    ext w
    simp [and_comm]
  have e₂ : (G.neighborFinset v).filter (· ∉ S) = (univ \ S).filter (G.Adj v) := by
    ext w
    simp [and_comm]
  unfold count
  rw [← e₁, ← e₂, card_filter_add_card_filter_not, card_neighborFinset_eq_degree]

lemma count_swap (A B : Finset V) :
    ∑ v ∈ A, count G B v = ∑ v ∈ B, count G A v := by
  have he (X : Finset V) (v : V) : count G X v =
      ∑ w ∈ X, if G.Adj v w then 1 else 0 := by rw [sum_boole]; rfl
  simp_rw [he]
  rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => if_congr (G.adj_comm w v) rfl rfl

def onSet (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj u v := u ∈ S ∧ v ∈ S ∧ G.Adj u v
  symm := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩
  loopless := ⟨fun v h => G.loopless.irrefl v h.2.2⟩

instance (S : Finset V) : DecidableRel (onSet G S).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))

lemma count_in_set_eq (S : Finset V) :
    (∑ v ∈ S, count G S v) = 2 * (onSet G S).edgeFinset.card := by
  rw [← (onSet G S).sum_degrees_eq_twice_card_edges]
  have h (v : V) : (onSet G S).degree v = if v ∈ S then count G S v else 0 := by
    rw [← card_neighborFinset_eq_degree]
    by_cases hv : v ∈ S
    · rw [ite_eq_left hv]
      congr 1
      ext w
      simp only [mem_neighborFinset, mem_filter]
      change (v ∈ S ∧ w ∈ S ∧ G.Adj v w) ↔ _
      simp [hv]
    · rw [ite_eq_right hv]
      apply card_eq_zero.mpr
      ext w
      simp only [mem_neighborFinset, notMem_empty, iff_false]
      exact fun hh => hv hh.1
  simp_rw [h]
  rw [sum_ite]
  simp

lemma degree_pos_tree (t : G.IsTree) (hn : 1 < Fintype.card V) (v : V) :
    1 ≤ G.degree v := by
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨u, hu⟩ := t.connected.preconnected.exists_adj_of_nontrivial v
  exact card_pos.mpr ⟨u, (mem_neighborFinset G v u).mpr hu⟩

/-- The usual nonleaf bound, retaining the parity of the chosen total dominating set. -/
lemma parity_bound (t : G.IsTree) (hn : 1 < Fintype.card V)
    (S : Finset V) (hs : Total G S) :
    Fintype.card V - (verticesOfDegree G 1).card + 2 ≤ S.card + 2 * (S.card / 2) := by
  classical
  let Q : Finset V := univ \ S
  let O := Q.filter (fun v => G.degree v ≠ 1)
  let C := (univ : Finset V).filter (fun v => G.degree v ≠ 1)
  let e := (onSet G S).edgeFinset.card
  have hnQ : Q.card + S.card = Fintype.card V := by
    simpa [Q] using (card_sdiff_add_card_eq_card (subset_univ S))
  have hpos (v : V) : 1 ≤ count G S v := by
    obtain ⟨w, hw, he⟩ := hs v
    exact card_pos.mpr ⟨w, mem_filter.mpr ⟨hw, he⟩⟩
  have hs2 : S.card ≤ 2 * e := by
    rw [show 2 * e = ∑ v ∈ S, count G S v from (count_in_set_eq S).symm]
    simpa using sum_le_sum (fun v (_ : v ∈ S) => hpos v)
  have hQ : Q.card ≤ ∑ v ∈ Q, count G S v := by
    simpa using sum_le_sum (fun v (_ : v ∈ Q) => hpos v)
  have hOut : Q.card + O.card ≤ ∑ v ∈ Q, G.degree v := by
    rw [show Q.card = ∑ _v ∈ Q, (1 : ℕ) by simp, show O.card =
        ∑ v ∈ Q, if G.degree v ≠ 1 then 1 else 0 by rw [sum_boole]; rfl, ← sum_add_distrib]
    apply sum_le_sum
    intro v _
    have hd := degree_pos_tree t hn v
    split <;> omega
  have hIn : 2 * e + Q.card ≤ ∑ v ∈ S, G.degree v := by
    rw [show 2 * e = ∑ v ∈ S, count G S v from (count_in_set_eq S).symm]
    calc
      _ ≤ (∑ v ∈ S, count G S v) + ∑ v ∈ Q, count G S v := Nat.add_le_add_left hQ _
      _ = _ := by
        rw [count_swap Q S, ← sum_add_distrib]
        exact sum_congr rfl fun v _ => count_split S v
  have htotal : (∑ v ∈ Q, G.degree v) + (∑ v ∈ S, G.degree v) =
      2 * (Fintype.card V - 1) := by
    have hh := t.card_edgeFinset
    rw [sum_sdiff (subset_univ S), sum_degrees_eq_twice_card_edges]
    omega
  have hC : C.card ≤ O.card + S.card := by
    have hj : C ⊆ O ∪ S := by
      intro v hv
      have hh := (mem_filter.mp hv).2
      by_cases hp : v ∈ S
      · exact mem_union.mpr (Or.inr hp)
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hp⟩,hh⟩))
    exact (card_le_card hj).trans (card_union_le _ _)
  have ec : (verticesOfDegree G 1).card + C.card = Fintype.card V := by
    simpa [verticesOfDegree, C] using
      (card_filter_add_card_filter_not (s := (univ : Finset V)) (fun v => G.degree v = 1))
  omega


lemma leaves_identity (t : G.IsTree) (hn : 1 < Fintype.card V) :
    (verticesOfDegree G 1).card = 2 + ∑ v : V, (G.degree v - 2) := by
  have he : (∑ v : V, (G.degree v + (if G.degree v = 1 then 1 else 0))) =
      ∑ v : V, ((G.degree v - 2) + 2) := by
    apply sum_congr rfl
    intro v _
    have hp := degree_pos_tree t hn v
    split <;> omega
  rw [sum_add_distrib, sum_add_distrib, sum_degrees_eq_twice_card_edges] at he
  have hcard := t.card_edgeFinset
  simp only [sum_boole, sum_const, card_univ, nsmul_eq_mul] at he
  change 2 * G.edgeFinset.card + (verticesOfDegree G 1).card =
      (∑ v : V, (G.degree v - 2)) + Fintype.card V * 2 at he
  omega

noncomputable def branchingDegrees (G : SimpleGraph V) [DecidableRel G.Adj] : Finset ℕ :=
  (univ.image (fun v => G.degree v)).filter (fun k => 3 ≤ k)

lemma branches_bound (t : G.IsTree) (hn : 1 < Fintype.card V) :
    3 * (branchingDegrees G).card ≤ (verticesOfDegree G 1).card + 1 := by
  classical
  let B := branchingDegrees G
  let I := (univ : Finset V).image (fun v => G.degree v)
  let f : ℕ → ℕ := fun k => k - 2
  have hsum : (∑ k ∈ B, f k) ≤ ∑ v : V, f (G.degree v) := by
    have hb : B ⊆ I := filter_subset _ _
    refine (sum_le_sum_of_subset_of_nonneg hb (fun _ _ _ => Nat.zero_le _)).trans ?_
    rw [← sum_fiberwise_of_maps_to (g := fun v => G.degree v) (s := (univ : Finset V)) (t := I)
      (fun v _ => mem_image_of_mem (fun u : V => G.degree u) (mem_univ v)) (fun v => f (G.degree v))]
    apply sum_le_sum
    intro k hk
    obtain ⟨v, _, hv⟩ := mem_image.mp hk
    have hmem : v ∈ (univ : Finset V).filter (fun u => G.degree u = k) :=
      mem_filter.mpr ⟨mem_univ _,hv⟩
    calc
      f k = f (G.degree v) := congrArg f hv.symm
      _ ≤ _ := single_le_sum (f := fun u : V => f (G.degree u)) (fun _ _ => Nat.zero_le _) hmem
  let g : ℕ → ℕ := fun k => (if k = 3 then 2 else 0) + (if k = 4 then 1 else 0)
  have hg : ∑ k ∈ B, g k ≤ 3 := by
    have h3 : (∑ k ∈ B, if k = 3 then (2 : ℕ) else 0) ≤ 2 := by
      rw [sum_ite_eq']
      split <;> omega
    have h4 : (∑ k ∈ B, if k = 4 then (1 : ℕ) else 0) ≤ 1 := by
      rw [sum_ite_eq']
      split <;> omega
    dsimp [g]
    rw [sum_add_distrib]
    omega
  have hi : (∑ _k ∈ B, (3 : ℕ)) ≤ ∑ k ∈ B, (f k + g k) := by
    apply sum_le_sum
    intro k hk
    have h := (mem_filter.mp hk).2
    dsimp [f,g]
    split <;> split <;> omega
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at hi
  have he := leaves_identity t hn
  dsimp [f] at hsum hi
  change B.card * 3 ≤ _ at hi
  change 3 * B.card ≤ _
  omega

lemma distinctDegrees_le (t : G.IsTree) (hn : 1 < Fintype.card V) :
    distinctDegrees G ≤ (branchingDegrees G).card + 2 := by
  unfold distinctDegrees
  have h : univ.image (fun v => G.degree v) ⊆ insert 1 (insert 2 (branchingDegrees G)) := by
    intro k hk
    obtain ⟨v, _, rfl⟩ := mem_image.mp hk
    have hp := degree_pos_tree t hn v
    simp only [mem_insert]
    by_cases h3 : 3 ≤ G.degree v
    · exact Or.inr (Or.inr (mem_filter.mpr ⟨hk,h3⟩))
    · have h : G.degree v = 1 ∨ G.degree v = 2 := by omega
      tauto
  have h1 := card_insert_le 1 (insert 2 (branchingDegrees G))
  have h2 := card_insert_le 2 (branchingDegrees G)
  have hh := card_le_card h
  omega

lemma inside_ge (G : SimpleGraph V) [DecidableRel G.Adj] :
    (verticesOfDegree G 2).card + (branchingDegrees G).card ≤
      Fintype.card V - (verticesOfDegree G 1).card := by
  classical
  let N := (univ : Finset V).filter (fun v => G.degree v ≠ 1)
  let B := (univ : Finset V).filter (fun v => 3 ≤ G.degree v)
  have e : B.image (fun v => G.degree v) = branchingDegrees G := by
    ext k
    constructor
    · intro h
      obtain ⟨v,hv,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _), (mem_filter.mp hv).2⟩
    · intro h
      obtain ⟨ho,hb⟩ := mem_filter.mp h
      obtain ⟨v,_,rfl⟩ := mem_image.mp ho
      exact mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_univ _,hb⟩,rfl⟩
  have hbl : (branchingDegrees G).card ≤ B.card := by rw [← e]; exact card_image_le
  have hdis : Disjoint (verticesOfDegree G 2) B := by
    apply Finset.disjoint_left.mpr
    intro v hv hb
    have he := (mem_filter.mp hv).2
    have hk := (mem_filter.mp hb).2
    omega
  have hs : verticesOfDegree G 2 ∪ B ⊆ N := by
    intro v hv
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases mem_union.mp hv with h | h
    · have he := (mem_filter.mp h).2
      omega
    · have he := (mem_filter.mp h).2
      omega
  have hc := card_le_card hs
  rw [card_union_of_disjoint hdis] at hc
  have he : (verticesOfDegree G 1).card + N.card = Fintype.card V := by
    simpa [verticesOfDegree, N] using
      (card_filter_add_card_filter_not (s := (univ : Finset V)) (fun v => G.degree v = 1))
  omega

/-- The full conjecture under the unique-mode reading. In fact strict comparison
with the number of leaves suffices; other degrees need not enter the assumption. -/
theorem conjecture367_strict (t : G.IsTree) (hV : 2 < Fintype.card V)
    (hmode : (verticesOfDegree G 1).card < (verticesOfDegree G 2).card)
    (S : Finset V) (hs : Total G S) :
    4 * distinctDegrees G ≤ 3 * S.card := by
  have hn : 1 < Fintype.card V := by omega
  let d := distinctDegrees G
  let b := (branchingDegrees G).card
  let i := Fintype.card V - (verticesOfDegree G 1).card
  let l := (verticesOfDegree G 1).card
  let n₂ := (verticesOfDegree G 2).card
  let s := S.card
  have hi : n₂ + b ≤ i := inside_ge G
  have hd : d ≤ b+2 := distinctDegrees_le t hn
  have hl : 3*b ≤ l+1 := branches_bound t hn
  have hl₂ : 2 ≤ l := by have he := leaves_identity t hn; dsimp [l]; omega
  have hp : i+2 ≤ s+2*(s/2) := parity_bound t hn S hs
  change l < n₂ at hmode
  change 4*d ≤ 3*s
  omega


noncomputable def dominatingSets (G : SimpleGraph V) : Finset (Finset V) := by
  classical
  exact Finset.univ.powerset.filter (Total G)

lemma dominatingSets_nonempty (t : G.IsTree) (hV : 2 < Fintype.card V) :
    (dominatingSets G).Nonempty := by
  classical
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine ⟨Finset.univ, mem_filter.mpr ⟨by simp, ?_⟩⟩
  intro v
  obtain ⟨u, h⟩ := t.connected.preconnected.exists_adj_of_nontrivial v
  exact ⟨u, mem_univ _, h⟩

noncomputable def totalDominationNumber (G : SimpleGraph V)
    (h : (dominatingSets G).Nonempty) : ℕ :=
  (dominatingSets G).inf' h Finset.card

lemma totalDominationNumber_attain (t : G.IsTree) (hV : 2 < Fintype.card V) :
    ∃ S, Total G S ∧ S.card = totalDominationNumber G (dominatingSets_nonempty t hV) := by
  classical
  obtain ⟨S, hs, hmin⟩ := exists_min_image (dominatingSets G) Finset.card
    (dominatingSets_nonempty t hV)
  exact ⟨S, (mem_filter.mp hs).2,
    le_antisymm (le_inf' _ _ hmin) (inf'_le _ hs)⟩

theorem conjecture367 (t : G.IsTree) (hV : 2 < Fintype.card V)
    (hmode : ∀ k : ℕ, k ≠ 2 →
      (verticesOfDegree G k).card < (verticesOfDegree G 2).card) :
    4 * distinctDegrees G ≤ 3 * totalDominationNumber G (dominatingSets_nonempty t hV) := by
  obtain ⟨S,hS,hcard⟩ := totalDominationNumber_attain t hV
  rw [← hcard]
  exact conjecture367_strict t hV (hmode 1 (by decide)) S hS

#print axioms conjecture367
#print axioms conjecture367_strict
#print axioms parity_bound
end Graffiti367
