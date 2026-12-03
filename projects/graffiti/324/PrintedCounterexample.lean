import Lean

/-!
Graffiti.pc / Written on the Wall II #324 (4 March 2007).
This file formalizes the overlined neighborhood printed in the catalogue:
the complement of the union of the two endpoint neighborhoods in the
complement graph. In the original graph that is exactly the common
neighborhood of the two nonadjacent endpoints.
-/
namespace Graffiti324

structure Graph (n : Nat) where
  adj : Fin n → Fin n → Bool
  loopless : ∀ v, adj v v = false
  symm : ∀ u v, adj u v = adj v u

inductive Reach {n : Nat} (G : Graph n) : Fin n → Fin n → Prop where
  | refl (v) : Reach G v v
  | cons {u v w} : G.adj u v = true → Reach G v w → Reach G u w

def Connected {n : Nat} (G : Graph n) : Prop := ∀ u v, Reach G u v

theorem Reach.trans {n : Nat} {G : Graph n} {u v w : Fin n}
    (h : Reach G u v) (k : Reach G v w) : Reach G u w := by
  induction h with
  | refl => exact k
  | cons e _ ih => exact .cons e (ih k)

theorem Reach.reverse {n : Nat} {G : Graph n} {u v : Fin n}
    (h : Reach G u v) : Reach G v u := by
  induction h with
  | refl v => exact .refl v
  | @cons u v w e _ ih =>
    exact ih.trans (.cons ((G.symm v u).trans e) (.refl u))

def vertices (n : Nat) : List (Fin n) := List.ofFn id

def insertDesc (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≥ y then x :: y :: ys else y :: insertDesc x ys

def sortDesc : List Nat → List Nat
  | [] => []
  | x :: xs => insertDesc x (sortDesc xs)

def hh : Nat → List Nat → Nat
  | 0, ds => ds.length
  | fuel + 1, ds =>
    match sortDesc ds with
    | [] => 0
    | 0 :: tail => tail.length + 1
    | (d+1) :: tail =>
      hh fuel ((tail.take (d+1)).map (fun e => e-1) ++ tail.drop (d+1))

def residue {n : Nat} (G : Graph n) : Nat :=
  hh n ((vertices n).map fun u => ((vertices n).filter (G.adj u)).length)

def compAdj {n : Nat} (G : Graph n) (u v : Fin n) : Bool :=
  (u != v) && !(G.adj u v)

/-- Cardinality of the complement of the neighborhood of edge uv in Gᶜ. -/
def outsideCompEdgeNeighborhood {n : Nat} (G : Graph n) (u v : Fin n) : Nat :=
  ((vertices n).filter fun w => !(compAdj G u w || compAdj G v w)).length

def TotalDominates {n : Nat} (G : Graph n) (S : List (Fin n)) : Prop :=
  ∀ v, ∃ u ∈ S, G.adj v u = true

/-- A finite set is inclusion-minimal iff all single deletions fail. -/
def MinimalTD {n : Nat} (G : Graph n) (S : List (Fin n)) : Prop :=
  S.Nodup ∧ TotalDominates G S ∧
    ∀ u ∈ S, ¬ TotalDominates G (S.filter (· != u))

def WellTotalDominated {n : Nat} (G : Graph n) : Prop :=
  ∀ S T, MinimalTD G S → MinimalTD G T → S.length = T.length

def P5 : Graph 5 where
  adj u v := (u.val + 1 == v.val) || (v.val + 1 == u.val)
  loopless := by decide
  symm := by decide

theorem P5_connected : Connected P5 := by
  have paths (v : Fin 5) : Reach P5 0 v := by
    have h : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by
      have hv := v.isLt
      have eq (i : Fin 5) (h : v.val = i.val) : v = i := Fin.ext h
      by_cases h0 : v.val = 0
      · exact Or.inl (eq 0 h0)
      by_cases h1 : v.val = 1
      · exact Or.inr (Or.inl (eq 1 h1))
      by_cases h2 : v.val = 2
      · exact Or.inr (Or.inr (Or.inl (eq 2 h2)))
      by_cases h3 : v.val = 3
      · exact Or.inr (Or.inr (Or.inr (Or.inl (eq 3 h3))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (eq 4 (by omega)))))
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact .refl 0
    · exact .cons (v := 1) (by decide) (.refl 1)
    · exact .cons (v := 1) (by decide) (.cons (v := 2) (by decide) (.refl 2))
    · exact .cons (v := 1) (by decide)
        (.cons (v := 2) (by decide) (.cons (v := 3) (by decide) (.refl 3)))
    · exact .cons (v := 1) (by decide)
        (.cons (v := 2) (by decide) (.cons (v := 3) (by decide)
          (.cons (v := 4) (by decide) (.refl 4))))
  intro u v
  exact (paths u).reverse.trans (paths v)

theorem P5_residue : residue P5 = 2 := by decide

theorem P5_edge_bound : ∀ u v, compAdj P5 u v = true →
    outsideCompEdgeNeighborhood P5 u v ≤ 1 := by decide

instance dTD {n : Nat} (G : Graph n) (S : List (Fin n)) :
    Decidable (TotalDominates G S) := by
  unfold TotalDominates
  infer_instance

instance dMinTD {n : Nat} (G : Graph n) (S : List (Fin n)) :
    Decidable (MinimalTD G S) := by
  unfold MinimalTD
  infer_instance

theorem P5_not_well : ¬ WellTotalDominated P5 := by
  intro h
  have hs : MinimalTD P5 [1, 2, 3] := by decide
  have ht : MinimalTD P5 [0, 1, 3, 4] := by decide
  have hbad := h [1, 2, 3] [0, 1, 3, 4] hs ht
  exact (by decide : ¬ (3:Nat) = 4) hbad

/-- Complete counterexample to the printed #324. -/
theorem disproof :
    ¬ (∀ (n : Nat) (G : Graph n), 1 < n → Connected G →
      (∀ u v, compAdj G u v = true →
        outsideCompEdgeNeighborhood G u v ≤ 1 + residue G) →
      WellTotalDominated G) := by
  intro h
  apply P5_not_well (h 5 P5 (by decide) P5_connected ?_)
  intro u v hu
  rw [P5_residue]
  exact Nat.le_trans (P5_edge_bound u v hu) (by decide)

#print axioms disproof
end Graffiti324

