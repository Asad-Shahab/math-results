import Std

namespace WrittenOnTheWall384b

/-- Vertices are the natural numbers strictly below n. Values of the Boolean
    adjacency function on any other arguments have no effect. -/
abbrev Adjacency := Nat → Nat → Bool

def Simple (n : Nat) (adj : Adjacency) : Prop :=
  (∀ v, v < n → adj v v = false) ∧
  (∀ u, u < n → ∀ v, v < n → adj u v = adj v u)

/-- Every cut with two nonempty sides has a crossing edge. -/
def Connected (n : Nat) (adj : Adjacency) : Prop :=
  ∀ side : Nat → Bool,
    (∃ u, u < n ∧ side u = true) →
    (∃ v, v < n ∧ side v = false) →
    ∃ u, u < n ∧ ∃ v, v < n ∧
      side u = true ∧ side v = false ∧ adj u v = true

/-- Each triangle at v appears once, indexed by its two other vertices b < a. -/
def triangleAt (n : Nat) (adj : Adjacency) (v : Nat) : Nat :=
  ((List.range n).map fun a =>
    ((List.range a).filter fun b => adj v a && adj v b && adj b a).length).foldl Nat.add 0

def triangleValues (n : Nat) (adj : Adjacency) : List Nat :=
  ((List.range n).map (triangleAt n adj)).eraseDups

def CanOmit (n : Nat) (adj : Adjacency) (omitted : Nat → Bool) : Prop :=
  ∀ v, v < n → omitted v = true →
    ∃ a, a < n ∧ ∃ b, b < n ∧ a ≠ b ∧
      omitted a = false ∧ omitted b = false ∧
      adj v a = true ∧ adj v b = true

/-- Exact target. Two times the number omitted is at least the number of
    attained local triangle counts, equivalently the catalogue's floor bound. -/
def Conjecture : Prop :=
  ∀ n, 2 < n → ∀ adj : Adjacency, Simple n adj → Connected n adj →
    ∃ omitted : Nat → Bool, CanOmit n adj omitted ∧
      (triangleValues n adj).length ≤ 2 * ((List.range n).filter omitted).length

private def triangleWithLeaf (a b : Nat) : Bool :=
  (a < 3 && b < 3 && a != b) || (a == 0 && b == 3) || (b == 0 && a == 3)

example : triangleValues 4 triangleWithLeaf = [1, 0] := by decide
example : (triangleValues 3 (fun a b => a != b)).length = 1 := by decide

end WrittenOnTheWall384b
