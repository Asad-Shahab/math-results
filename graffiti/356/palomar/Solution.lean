module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Real.Basic
public import Graffiti356.Finish
public import Mathlib.Tactic.Positivity

/-! # Graffiti.pc / Written on the Wall II #356

In a tree with more than two vertices, the number of central vertices
times the average positive distance to the leaf set is at most the
total domination number. The average is taken over nonleaves only.
Source: Ermelinda DeLaViña's Written on the Wall II catalogue, #356.
The presentation below follows the Formal Conjectures statement. -/

@[expose] public section

namespace Graffiti356Palomar

open SimpleGraph Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Finset representation using one fixed classical membership decision procedure. -/
noncomputable def setFinset (S : Set V) : Finset V :=
  open scoped Classical in S.toFinset

/-- Minimum graph distance to a finite set, with zero for the empty set. -/
noncomputable def distToSet (G : SimpleGraph V) (v : V) (S : Set V) : ℕ :=
  open scoped Classical in
  if h : (setFinset S).Nonempty then
    ((setFinset S).image (fun s => G.dist v s)).min' (Finset.Nonempty.image h _)
  else 0

/-- The minimum size of a set that supplies a neighbor for every vertex. -/
noncomputable def totalDominationNumber (G : SimpleGraph V) : ℕ :=
  sInf {n | ∃ D : Finset V, (∀ v, ∃ w ∈ D, G.Adj v w) ∧ D.card = n}

theorem conjecture356 (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (hn : 2 < Fintype.card V) :
    let L : Set V := {v | T.degree v = 1}
    let P := Finset.univ.filter fun v => 0 < distToSet T v L
    (T.center.ncard : ℝ) * ((∑ v ∈ P, distToSet T v L : ℕ) : ℝ) / P.card ≤
      totalDominationNumber T := by
  classical
  dsimp only
  let L : Set V := {v | T.degree v = 1}
  let k := Graffiti356.exists_leaf hT hn
  have hL : setFinset L = Graffiti356.leaves T := by
    ext v
    simp [setFinset, L, Graffiti356.leaves]
  have hnear (v : V) :
      distToSet T v L = Graffiti356.leafDistance T k v := by
    have hne : (setFinset L).Nonempty := by
      rw [hL]
      exact k
    unfold distToSet
    split
    next h =>
      apply le_antisymm
      · unfold Graffiti356.leafDistance
        apply Finset.le_inf'
        intro l hl
        have hl' : l ∈ setFinset L := by rwa [hL]
        exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨l, hl', rfl⟩)
      · let F := (setFinset L).image (fun l : V => T.dist v l)
        have hF : F.Nonempty := Finset.Nonempty.image h _
        have hm : F.min' hF ∈ F := Finset.min'_mem F hF
        change F.min' hF ∈ (setFinset L).image (fun l : V => T.dist v l) at hm
        obtain ⟨l, hl, he⟩ := Finset.mem_image.mp hm
        change Graffiti356.leafDistance T k v ≤ F.min' hF
        rw [← he]
        have hl' : l ∈ Graffiti356.leaves T := by rwa [← hL]
        exact Finset.inf'_le _ hl'
    next h => exact (h hne).elim
  have hP : Finset.univ.filter (fun v => 0 < distToSet T v L) = Graffiti356.inside T := by
    ext v
    simp [Graffiti356.inside, hnear, Graffiti356.leafDistance_pos_iff hT k]
  have hcenter : T.center.ncard = (Graffiti356.centers T).card := by
    classical
    simpa only [Graffiti356.centers] using
      (Set.ncard_eq_toFinset_card T.center (Set.toFinite T.center))
  have hDexists : ∃ D : Finset V, Graffiti356.TotallyDominates T D := by
    obtain ⟨D, hD⟩ := Graffiti356.totalDominators_nonempty hT hn
    exact ⟨D, (Finset.mem_filter.mp hD).2⟩
  have hmin : ∃ D : Finset V, Graffiti356.TotallyDominates T D ∧
      D.card = totalDominationNumber T := by
    let A : Set ℕ := {n | ∃ D : Finset V, (∀ v, ∃ w ∈ D, T.Adj v w) ∧ D.card = n}
    have hA : A.Nonempty := by
      obtain ⟨D, hD⟩ := hDexists
      exact ⟨D.card, D, hD, rfl⟩
    exact (Nat.sInf_mem hA : sInf A ∈ A)
  obtain ⟨D, hD, hcard⟩ := hmin
  obtain ⟨hbound, hC, hI⟩ := Graffiti356.twice_mean_nearest_leaf hT hn k D hD
  change (T.center.ncard : ℝ) *
      ((∑ v ∈ Finset.univ.filter (fun v => 0 < distToSet T v L), distToSet T v L : ℕ) : ℝ) /
      (Finset.univ.filter (fun v => 0 < distToSet T v L)).card ≤ _
  rw [hP, hcenter]
  simp only [hnear]
  have hpos : (0 : ℝ) < (Graffiti356.inside T).card := by
    exact_mod_cast Finset.card_pos.mpr hI
  apply (div_le_iff₀ hpos).mpr
  have hnBound : (Graffiti356.centers T).card *
      (∑ v ∈ Graffiti356.inside T, Graffiti356.leafDistance T k v) ≤
      totalDominationNumber T * (Graffiti356.inside T).card :=
    (Nat.mul_le_mul_right _ hC).trans (hcard ▸ hbound)
  exact_mod_cast hnBound

end Graffiti356Palomar
