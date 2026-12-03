import Graffiti367.Bounds

namespace Graffiti367
open SimpleGraph Finset
set_option linter.unusedSectionVars false

def parentGraph {n : ℕ} (p : Fin n → Fin n) : SimpleGraph (Fin n) where
  Adj i j := (i < j ∧ p j = i) ∨ (j < i ∧ p i = j)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ => by simp⟩

instance {n : ℕ} (p : Fin n → Fin n) : DecidableRel (parentGraph p).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

lemma parentGraph_connected {n : ℕ} (p : Fin (n+1) → Fin (n+1))
    (hp : ∀ u, 0 < u.val → p u < u) : (parentGraph p).Connected := by
  have hr (k : ℕ) : ∀ v : Fin (n+1), v.val = k → (parentGraph p).Reachable v 0 := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro v h
      by_cases hzero : k = 0
      · have ev : v = 0 := Fin.ext (by simpa using h.trans hzero)
        subst v
        exact ⟨Walk.nil⟩
      · have hh := hp v (by omega)
        have hvp : (p v).val < k := by
          change (p v).val < v.val at hh
          rwa [h] at hh
        exact (show (parentGraph p).Adj v (p v) from Or.inr ⟨hh,rfl⟩).reachable.trans
          (ih _ hvp _ rfl)
  exact ⟨fun u v => (hr _ u rfl).trans (hr _ v rfl).symm⟩

def p4 (v : Fin 4) : Fin 4 := ⟨v.val-1, by omega⟩
def g4 : SimpleGraph (Fin 4) := parentGraph p4
instance : DecidableRel g4.Adj := inferInstanceAs (DecidableRel (parentGraph p4).Adj)

def p12 (v : Fin 12) : Fin 12 :=
  if v.val < 7 then ⟨v.val-1, by omega⟩ else if v.val < 9 then 0 else 6
def g12 : SimpleGraph (Fin 12) := parentGraph p12
instance : DecidableRel g12.Adj := inferInstanceAs (DecidableRel (parentGraph p12).Adj)

theorem tree4 : g4.IsTree := by
  apply isTree_iff_connected_and_card.mpr
  refine ⟨parentGraph_connected p4 (by intro u h; change u.val-1 < u.val; omega), ?_⟩
  have h := g4.two_mul_card_edgeFinset
  have hc : ((univ : Finset (Fin 4 × Fin 4)).filter (fun e => g4.Adj e.1 e.2)).card = 6 := by decide
  rw [hc] at h
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card, Fintype.card_fin]
  omega

theorem tree12 : g12.IsTree := by
  apply isTree_iff_connected_and_card.mpr
  have hp (u : Fin 12) (h : 0 < u.val) : p12 u < u := by
    change (p12 u).val < u.val
    unfold p12
    split
    · change u.val-1 < u.val
      omega
    · split
      · change 0 < u.val
        exact h
      · change 6 < u.val
        omega
  refine ⟨parentGraph_connected p12 hp, ?_⟩
  have h := g12.two_mul_card_edgeFinset
  have hc : ((univ : Finset (Fin 12 × Fin 12)).filter (fun e => g12.Adj e.1 e.2)).card = 22 := by decide
  rw [hc] at h
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card, Fintype.card_fin]
  omega

def IsDegreeMode (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (d : ℕ) : Prop :=
  ∀ k : ℕ, (verticesOfDegree G k).card ≤ (verticesOfDegree G d).card

theorem mode4 : IsDegreeMode g4 2 := by
  have hd : ∀ v : Fin 4, g4.degree v = 1 ∨ g4.degree v = 2 := by decide
  intro k
  by_cases hk1 : k = 1
  · subst k; decide
  by_cases hk2 : k = 2
  · subst k; exact le_rfl
  have he : verticesOfDegree g4 k = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    have he := (mem_filter.mp hv).2
    rcases hd v with h | h <;> omega
  simp [he]

theorem mode12 : IsDegreeMode g12 2 := by
  have hd : ∀ v : Fin 12, 1 ≤ g12.degree v ∧ g12.degree v ≤ 4 := by decide
  intro k
  by_cases hk : 1 ≤ k ∧ k ≤ 4
  · have he : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases he with rfl | rfl | rfl | rfl <;> decide
  · have he : verticesOfDegree g12 k = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      have he := (mem_filter.mp hv).2
      exact hk (he ▸ hd v)
    simp [he]

theorem tied4 :
    ∃ (G : SimpleGraph (Fin 4)) (h : DecidableRel G.Adj),
      G.IsTree ∧ @IsDegreeMode _ G _ h 2 ∧
      ∃ S : Finset (Fin 4), Total G S ∧ 3 * S.card < 4 * @distinctDegrees _ _ G h := by
  refine ⟨g4, inferInstance, tree4, mode4, {1,2}, ?_, ?_⟩
  · unfold Total
    decide
  · decide

theorem tied12 :
    ∃ (G : SimpleGraph (Fin 12)) (h : DecidableRel G.Adj),
      G.IsTree ∧ @IsDegreeMode _ G _ h 2 ∧
      ∃ S : Finset (Fin 12), Total G S ∧ 3 * S.card < 4 * @distinctDegrees _ _ G h := by
  refine ⟨g12, inferInstance, tree12, mode12, {0,1,4,5,6}, ?_, ?_⟩
  · unfold Total
    decide
  · decide

theorem gamma12 :
    totalDominationNumber g12 (dominatingSets_nonempty tree12 (by decide)) = 5 := by
  classical
  let S : Finset (Fin 12) := {0,1,4,5,6}
  have hS : Total g12 S := by unfold Total S; decide
  have hSc : S.card = 5 := by decide
  have hbound₁ : totalDominationNumber g12 (dominatingSets_nonempty tree12 (by decide)) ≤ S.card :=
    inf'_le _ (show S ∈ dominatingSets g12 from mem_filter.mpr ⟨by simp,hS⟩)
  obtain ⟨D, hd, hc⟩ := totalDominationNumber_attain tree12 (by decide)
  have hh := parity_bound tree12 (by decide) D hd
  have hex : Fintype.card (Fin 12) - (verticesOfDegree g12 1).card + 2 = 9 := by decide
  rw [hex, hc] at hh
  omega

theorem counterexample367_ties :
    IsDegreeMode g12 2 ∧
    3 * totalDominationNumber g12 (dominatingSets_nonempty tree12 (by decide)) <
      4 * distinctDegrees g12 := by
  refine ⟨mode12, ?_⟩
  rw [gamma12]
  decide

#print axioms counterexample367_ties
#print axioms gamma12
#print axioms tied4
#print axioms tied12

end Graffiti367
