/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
Independent statement for the fixed-density counting clause of Ben Green #17.
Adapted from Formal Conjectures at `9097e2f90e66`; see the repository README.
This statement file is not a proof. The separate density-threshold clause is not asserted here.
-/

@[expose] public section

open Filter

namespace Green17

abbrev F3 (n : ℕ) := Fin n → ZMod 3

/--
`IsRestrictedAP A x d` says that $x, x + d, x + 2d$ all lie in `A`, where the common difference
$d$ is a nonzero vector in $\{0, 1\}^n \subset \mathbb{F}_3^n$. Since $d \ne 0$, the three points
are distinct.
-/
def IsRestrictedAP {n : ℕ} (A : Finset (F3 n)) (x d : F3 n) : Prop :=
  d ≠ 0 ∧ (∀ i, d i = 0 ∨ d i = 1) ∧ x ∈ A ∧ x + d ∈ A ∧ x + 2 • d ∈ A

/--
`HasRestrictedAP A` says that `A` contains a 3-term progression whose common difference is a
nonzero vector in $\{0, 1\}^n$.
-/
def HasRestrictedAP {n : ℕ} (A : Finset (F3 n)) : Prop :=
  ∃ x d, IsRestrictedAP A x d

/--
`numRestrictedAPs A` is the number of pairs $(x, d)$ with $x \in \mathbb{F}_3^n$ and
$d \in \{0, 1\}^n \setminus \{0\}$ such that $x, x + d, x + 2d \in A$. There are
$3^n (2^n - 1)$ such pairs in all, which is about $6^n$.
-/
noncomputable def numRestrictedAPs {n : ℕ} (A : Finset (F3 n)) : ℕ :=
  Nat.card {p : F3 n × F3 n // IsRestrictedAP A p.1 p.2}

/--
Suppose that $A \subset \mathbb{F}_3^n$ is a set of density $\alpha$. For fixed $\alpha$, must
$A$ contain $\gg_\alpha 6^n$ 3-term progressions with nonzero common difference in
$\{0, 1\}^n$?

A progression is counted as a pair $(x, d)$, see `numRestrictedAPs`. We read $\gg_\alpha 6^n$ as
at least $c(\alpha) 6^n$ for all $n \ge n_0(\alpha)$. A bound for all $n$ is false: for $n = 1$
the set $\{0, 1\}$ has density $2/3$ and contains no such progression.
-/
theorem green_17.parts.ii :
    ∀ α : ℝ, 0 < α → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ A : Finset (F3 n),
      α * 3 ^ n ≤ (A.card : ℝ) → c * 6 ^ n ≤ (numRestrictedAPs A : ℝ) := by
  sorry

end Green17

