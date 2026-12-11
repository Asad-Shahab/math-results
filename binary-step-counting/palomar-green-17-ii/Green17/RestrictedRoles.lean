module
public import Green17.MixtureRestrictions

/-! The bounded middle and retained roles are invariant under the outer swap. -/
public section
open scoped BigOperators
namespace Green17

/-- Freeze the outside labels of one role at the atom word chosen by the
restriction, and evaluate the original role test on the assembled word. -/
@[expose] def restrictRole {I A : Type*} [DecidableEq I]
    (b : MixtureIndex I SymmetricPathAtom) (role : SymmetricPathAtom → A)
    (f : (I → A) → ℂ) (a : ↥b.1 → A) : ℂ :=
  f (fun i => if hi : i ∈ b.1 then a ⟨i,hi⟩ else role (b.2 ⟨i,hi⟩))

theorem restrictRole_map {I A : Type*} [DecidableEq I]
    (b : MixtureIndex I SymmetricPathAtom) (role : SymmetricPathAtom → A)
    (f : (I → A) → ℂ) (a : ↥b.1 → SymmetricPathAtom) :
    restrictRole b role f (fun i => role (a i)) =
      f (fun i => role (((maskWords b.1).symm (a,b.2)) i)) := by
  unfold restrictRole
  congr 1
  funext i
  by_cases h : i ∈ b.1 <;> simp [maskWords, h]

@[expose] def roleMiddle (a : SymmetricPathAtom) := a.2.1
@[expose] def roleEndY (a : SymmetricPathAtom) := a.2.2.2.1
@[expose] def roleEndZ (a : SymmetricPathAtom) := a.2.2.2.2

theorem invariant_role_word {I A : Type*} [DecidableEq I]
    (role : SymmetricPathAtom → A) (hrole : ∀ s, role (symAtomSwap s) = role s)
    (S : Finset I) (x : I → SymmetricPathAtom) :
    (fun i => role (swapSymmetricWord S x i)) = fun i => role (x i) := by
  funext i
  by_cases hi : i ∈ S <;> simp [swapSymmetricWord, hi, hrole]

/-- The actual three-path integrand satisfies the exact finite-mixture
restricted correlation estimate, with the bounded middle term removed. -/
theorem ternary_role_correlation_fourth_le {I : Type*} [Fintype I] [DecidableEq I]
    (u w : SymmetricPathAtom → ℝ) (α : ℝ)
    (hk : ∀ a, w a = α * symmetricAtomMass a + (1-α) * u a)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hu : ∀ a, 0 ≤ u a) (hu₁ : ∑ a, u a = 1)
    (f : (I → Sym3) → ℂ) (g h : (I → Triple Sym3) → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1) (hh : ∀ x, ‖h x‖ ≤ 1) :
    ‖∑ x : I → SymmetricPathAtom, (∏ i, (w (x i) : ℂ)) *
      ((f (outerWordPair x).1 * f (outerWordPair x).2) *
        (star (f (fun i => roleMiddle (x i))) *
          g (fun i => roleEndY (x i)) * h (fun i => roleEndZ (x i))))‖ ^ 4 ≤
      (∑ b, mixtureIndexMass α u b * wordSwapEnergy symUniform
        (restrictRole b Prod.fst f) (restrictRole b Prod.fst f)) *
      (∑ b, mixtureIndexMass α u b * wordSwapEnergy symUniform
        (restrictRole b (fun s => s.2.2.1) f) (restrictRole b (fun s => s.2.2.1) f)) := by
  let f₁ (b : MixtureIndex I SymmetricPathAtom) := restrictRole b Prod.fst f
  let f₃ (b : MixtureIndex I SymmetricPathAtom) := restrictRole b (fun s => s.2.2.1) f
  let k (b : MixtureIndex I SymmetricPathAtom) (a : ↥b.1 → SymmetricPathAtom) :=
    star (restrictRole b roleMiddle f (fun i => roleMiddle (a i))) *
      restrictRole b roleEndY g (fun i => roleEndY (a i)) *
      restrictRole b roleEndZ h (fun i => roleEndZ (a i))
  refine ternary_mixture_correlation_fourth_le u w α hk hα₀ hα₁ hu hu₁ _ f₁ f₃ k ?_ ?_ ?_
  · intro b S x
    unfold k
    rw [invariant_role_word roleMiddle (fun _ => rfl), invariant_role_word roleEndY (fun _ => rfl),
      invariant_role_word roleEndZ (fun _ => rfl)]
  · intro b x
    simp only [k, norm_mul, norm_star, restrictRole]
    calc
      _ ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul (hf _) (hg _) (norm_nonneg _) zero_le_one)
        (hh _) (norm_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  · intro b a
    simp only [k, f₁, f₃, outerWordPair, restrictRole_map]

end Green17
