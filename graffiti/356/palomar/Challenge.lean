module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Real.Basic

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
  sorry

end Graffiti356Palomar
