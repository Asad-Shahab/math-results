module

public import Green17.Statement
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

public section

open Filter
namespace Green17

/-- The progression predicate without the nonzero-step condition. -/
def IsRestrictedAPWithDiagonal {n : ℕ} (A : Finset (Fin n → ZMod 3))
    (x d : Fin n → ZMod 3) : Prop :=
  (∀ i, d i = 0 ∨ d i = 1) ∧ x ∈ A ∧ x + d ∈ A ∧ x + 2 • d ∈ A

/-- The number of ordered point/step pairs, counting zero steps. -/
noncomputable def numRestrictedAPsWithDiagonal {n : ℕ} (A : Finset (Fin n → ZMod 3)) : ℕ :=
  Nat.card {p : (Fin n → ZMod 3) × (Fin n → ZMod 3) //
    IsRestrictedAPWithDiagonal A p.1 p.2}

/-- The exact number removed when steps must be nonzero is the size of A. -/
theorem numRestrictedAPsWithDiagonal_eq {n : ℕ} (A : Finset (Fin n → ZMod 3)) :
    numRestrictedAPsWithDiagonal A = numRestrictedAPs A + A.card := by
  classical
  let P : (Fin n → ZMod 3) × (Fin n → ZMod 3) → Prop :=
    fun p => IsRestrictedAPWithDiagonal A p.1 p.2
  let U := (Finset.univ.filter P)
  have hfull : numRestrictedAPsWithDiagonal A = U.card := by
    rw [numRestrictedAPsWithDiagonal, Nat.card_eq_fintype_card]
    exact Fintype.card_subtype P
  have hnon : numRestrictedAPs A = (U.filter fun p => p.2 ≠ 0).card := by
    rw [numRestrictedAPs, Nat.card_eq_fintype_card]
    rw [Fintype.card_subtype (fun p : (Fin n → ZMod 3) × (Fin n → ZMod 3) =>
      IsRestrictedAP A p.1 p.2)]
    congr 1
    ext p
    simp [U, P, IsRestrictedAP, IsRestrictedAPWithDiagonal, and_left_comm, and_comm,
      and_assoc]
  let e : (Fin n → ZMod 3) ↪ (Fin n → ZMod 3) × (Fin n → ZMod 3) :=
    ⟨fun x => (x, 0), fun _ _ h => congrArg Prod.fst h⟩
  have hdiag : (U.filter fun p => ¬ p.2 ≠ 0) = A.map e := by
    ext p
    obtain ⟨x, d⟩ := p
    rw [Finset.mem_map]
    by_cases h : d = 0
    · subst d
      have hmem : (x, (0 : F3 n)) ∈ U.filter (fun p => ¬p.2 ≠ 0) ↔ x ∈ A := by
        simp [U, P, IsRestrictedAPWithDiagonal]
      rw [hmem]
      constructor
      · intro hx
        exact ⟨x, hx, rfl⟩
      · rintro ⟨a, ha, he⟩
        have haeq : a = x := congrArg Prod.fst he
        exact haeq ▸ ha
    · constructor
      · intro hp
        exact False.elim ((Finset.mem_filter.mp hp).2 h)
      · rintro ⟨a, _, he⟩
        exact False.elim (h (congrArg Prod.snd he).symm)
  rw [hfull, hnon, ← Finset.card_map e, ← hdiag]
  exact (U.card_filter_add_card_filter_not (fun p => p.2 ≠ 0)).symm

/-- The total number of vectors in F₃ⁿ. -/
theorem vector_card (n : ℕ) : Fintype.card (Fin n → ZMod 3) = 3 ^ n := by
  simp

/-- One admissible binary step for each Boolean vector. -/
@[expose] def binaryStep (n : ℕ) (b : Fin n → Bool) : Fin n → ZMod 3 :=
  fun i => if b i then 1 else 0

/-- The unrestricted admissible ordered point/step pairs number exactly 6ⁿ. -/
theorem binary_point_step_card (n : ℕ) :
    Fintype.card ((Fin n → ZMod 3) × (Fin n → Bool)) = 6 ^ n := by
  rw [Fintype.card_prod, vector_card]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [← mul_pow]
  rfl

/-- Boolean steps and the vectors with all coordinates in {0,1} are equivalent. -/
def binaryStepEquiv (n : ℕ) :
    (Fin n → Bool) ≃ {d : F3 n // ∀ i, d i = 0 ∨ d i = 1} where
  toFun b := ⟨binaryStep n b, fun i => by cases h : b i <;> simp [binaryStep, h]⟩
  invFun d i := decide (d.1 i = 1)
  left_inv b := by
    funext i
    cases h : b i <;> simp [binaryStep, h]
  right_inv d := by
    apply Subtype.ext
    funext i
    rcases d.2 i with h | h <;> simp [binaryStep, h]

/-- The count is exactly the number of pairs of an initial point and a Boolean
step whose three points belong to A, including the zero step. -/
theorem numRestrictedAPsWithDiagonal_eq_card_binary {n : ℕ} (A : Finset (F3 n)) :
    numRestrictedAPsWithDiagonal A =
      Nat.card {p : F3 n × (Fin n → Bool) //
        p.1 ∈ A ∧ p.1 + binaryStep n p.2 ∈ A ∧ p.1 + 2 • binaryStep n p.2 ∈ A} := by
  classical
  unfold numRestrictedAPsWithDiagonal
  apply Nat.card_congr
  refine {
    toFun := fun p => ⟨(p.1.1, (binaryStepEquiv n).symm ⟨p.1.2, p.2.1⟩), ?_⟩
    invFun := fun p => ⟨(p.1.1, binaryStep n p.1.2), ⟨((binaryStepEquiv n) p.1.2).2, p.2⟩⟩
    left_inv := ?_
    right_inv := ?_ }
  · have he : binaryStep n ((binaryStepEquiv n).symm ⟨p.1.2, p.2.1⟩) = p.1.2 :=
      congrArg Subtype.val (Equiv.apply_symm_apply (binaryStepEquiv n) ⟨p.1.2, p.2.1⟩)
    simpa only [he] using p.2.2
  · intro p
    apply Subtype.ext
    exact Prod.ext rfl
      (congrArg Subtype.val (Equiv.apply_symm_apply (binaryStepEquiv n) ⟨p.1.2, p.2.1⟩))
  · intro p
    apply Subtype.ext
    exact Prod.ext rfl (Equiv.symm_apply_apply (binaryStepEquiv n) p.1.2)

/-- On the full space every start and every binary step are admissible. -/
theorem numRestrictedAPsWithDiagonal_univ (n : ℕ) :
    numRestrictedAPsWithDiagonal (Finset.univ : Finset (F3 n)) = 6 ^ n := by
  classical
  rw [numRestrictedAPsWithDiagonal_eq_card_binary, Nat.card_eq_fintype_card]
  simp; rw [← mul_pow]; rfl

/-- This is the positive uniform normalized bound including the zero steps.
It is the analytic input, not a result established in this module. -/
@[expose] def DiagonalIncludedSupersaturation : Prop :=
  ∀ α : ℝ, 0 < α → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ A : Finset (Fin n → ZMod 3),
      α * 3 ^ n ≤ (A.card : ℝ) → c * 6 ^ n ≤ (numRestrictedAPsWithDiagonal A : ℝ)

/-- The fixed-density counting statement of Green 17, part (ii). -/
@[expose] def CountingClaim : Prop :=
  ∀ α : ℝ, 0 < α → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ A : Finset (Fin n → ZMod 3),
      α * 3 ^ n ≤ (A.card : ℝ) → c * 6 ^ n ≤ (numRestrictedAPs A : ℝ)

private theorem diag_eventually_le (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (3 : ℝ) ^ n ≤ (c / 2) * 6 ^ n := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / c)
  refine eventually_atTop.2 ⟨N, ?_⟩
  intro n hn
  have hNn : (2 / c : ℝ) < (n : ℝ) :=
    lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
  have hnp : (n : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ n * c :=
    (div_lt_iff₀ hc).mp (hNn.trans_le hnp) |>.le
  have hpow : (1 : ℝ) ≤ (c / 2) * (2 : ℝ) ^ n := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    simpa [mul_comm] using h2
  calc
    (3 : ℝ) ^ n = 1 * (3 : ℝ) ^ n := (one_mul _).symm
    _ ≤ (c / 2 * 2 ^ n) * 3 ^ n := mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = (c / 2) * 6 ^ n := by rw [mul_assoc, ← mul_pow]; norm_num

/-- A positive, asymptotic normalized count including zero steps implies the
actual nonzero-step statement, with half the constant. -/
theorem countingClaim_of_diagonalIncluded (h : DiagonalIncludedSupersaturation) :
    CountingClaim := by
  intro α hα
  obtain ⟨c, hc, hC⟩ := h α hα
  have hc2 : (0 : ℝ) < c / 2 := div_pos hc (by norm_num)
  refine ⟨c / 2, hc2, ?_⟩
  filter_upwards [hC, diag_eventually_le c hc] with n hall hdiag
  intro A hd
  have hcard : (A.card : ℝ) ≤ (3 : ℝ) ^ n := by
    exact_mod_cast (by rw [← vector_card n]; exact Finset.card_le_univ A :
      A.card ≤ 3 ^ n)
  have hcount := hall A hd
  rw [numRestrictedAPsWithDiagonal_eq, Nat.cast_add] at hcount
  have hsum : ((c / 2) * (6 : ℝ) ^ n) + ((c / 2) * (6 : ℝ) ^ n) =
      c * (6 : ℝ) ^ n := by rw [← add_mul, add_halves]
  apply le_of_add_le_add_right (b := (c / 2) * (6 : ℝ) ^ n)
  rw [hsum]
  exact hcount.trans (add_le_add (le_refl _) (hcard.trans hdiag))

/-- The positive-density asymptotic claims are equivalent; diagonal deletion is
the only direction that changes the positive constant. -/
theorem countingClaim_iff_diagonalIncluded :
    CountingClaim ↔ DiagonalIncludedSupersaturation := by
  refine ⟨?_, countingClaim_of_diagonalIncluded⟩
  intro h α hα
  obtain ⟨c, hc, hC⟩ := h α hα
  refine ⟨c, hc, ?_⟩
  filter_upwards [hC] with n hall
  intro A hd
  rw [numRestrictedAPsWithDiagonal_eq, Nat.cast_add]
  exact (hall A hd).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))


end Green17
