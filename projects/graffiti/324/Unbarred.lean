import StandardTrace
import Bridge

open Finset ReverseResidue Graffiti324Unbarred Graffiti324Count Graffiti324Bridge StandardTrace
namespace Graffiti324
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem nbors_compl (G : SimpleGraph V) (v : V) :
    nbors Gᶜ v = univ.erase v \ nbors G v := by
  classical
  ext w
  rw [nbors_mem,Finset.mem_sdiff,Finset.mem_erase,nbors_mem]
  change (v ≠ w ∧ ¬ G.Adj v w) ↔ ((w ≠ v ∧ w ∈ univ) ∧ ¬ G.Adj v w)
  simp [ne_comm]

theorem compl_degree (G : SimpleGraph V) (v : V) :
    (nbors Gᶜ v).card = Fintype.card V - 1 - (nbors G v).card := by
  classical
  rw [nbors_compl,Finset.card_sdiff_of_subset,
    Finset.card_erase_of_mem (Finset.mem_univ v),Finset.card_univ]
  intro w hw
  exact Finset.mem_erase.mpr ⟨((nbors_mem G v w).mp hw).ne.symm,Finset.mem_univ w⟩

theorem compl_deglist (G : SimpleGraph V) :
    complementDegrees (degs G univ) = degs Gᶜ univ := by
  unfold complementDegrees
  rw [degs_length,Finset.card_univ]
  unfold degs
  rw [List.map_map]
  apply List.map_congr_left
  intro v hv
  exact (compl_degree G v).symm

theorem unbarred (G : SimpleGraph V) {r : Nat}
    (htrace : HHTo r (degs G univ))
    (hm : ∀ u v, Gᶜ.Adj u v → (nbors Gᶜ u ∪ nbors Gᶜ v).card ≤ r+1)
    (S : Finset V) (hn : S.Nonempty) (hmtd : MinTD G S) : S.card = 2 := by
  classical
  have hu : (univ : Finset V).Nonempty := by
    obtain ⟨x,hx⟩ := hn
    exact ⟨x,Finset.mem_univ x⟩
  obtain ⟨z,hz,hmax⟩ := Finset.exists_max_image (univ : Finset V)
    (fun v => (nbors Gᶜ v).card) hu
  let D := (nbors Gᶜ z).card
  have hb : ∀ x, (nbors Gᶜ x).card ≤ D := fun x => hmax x (Finset.mem_univ x)
  have hcap : ∀ x ∈ complementDegrees (degs G univ), x ≤ D := by
    rw [compl_deglist]
    intro x hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
    exact hb v
  have hh := comp_trace htrace hcap
  rw [compl_deglist] at hh
  apply unbarred_via_trace Gᶜ ⟨z,rfl⟩ hb hh hm S hn
  simpa only [compl_compl] using hmtd

#print axioms unbarred


/-- The conventional well-total-dominated conclusion, under the notation
without the outer bar. The positive Havel--Hakimi trace is on G itself. -/
theorem well_total_dominated_unbarred (G : SimpleGraph V) [Nonempty V] {r : Nat}
    (htrace : HHTo r (degs G univ))
    (hm : ∀ u v, Gᶜ.Adj u v → (nbors Gᶜ u ∪ nbors Gᶜ v).card ≤ r+1) :
    ∀ S T : Finset V, MinTD G S → MinTD G T → S.card = T.card := by
  intro S T hs ht
  let v : V := Classical.choice (inferInstance : Nonempty V)
  have assert (A : Finset V) (h : MinTD G A) : A.card = 2 := by
    obtain ⟨u,hu,_⟩ := h.1 v
    exact unbarred G htrace hm A ⟨u,hu⟩ h
  exact (assert S hs).trans (assert T ht).symm

#print axioms well_total_dominated_unbarred

end Graffiti324
