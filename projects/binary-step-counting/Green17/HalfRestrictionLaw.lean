module
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Push

/-! Unconditional distribution of iterated independent fair half-restrictions.
The rectangular coin matrix includes unused coins: each round consults only
coordinates that survived the earlier rounds. -/

public section
open scoped BigOperators
namespace Green17
namespace HalfRestriction

abbrev Coins (I : Type) (t : ℕ) := I → Fin t → Bool

def roundMask {I : Type} [Fintype I] (bits : I → Bool) : Finset I :=
  Finset.univ.filter fun i => bits i = true

/-- Intersection of the masks of the first t rounds. -/
def survivor {I : Type} [Fintype I] (t : ℕ) (c : Coins I t) : Finset I :=
  Finset.univ.filter fun i => ∀ j, c i j = true

theorem mem_survivor {I : Type} [Fintype I] {t : ℕ} (c : Coins I t) (i : I) :
    i ∈ survivor t c ↔ ∀ j, c i j = true := by simp [survivor]

@[simp] theorem survivor_zero {I : Type} [Fintype I] (c : Coins I 0) :
    survivor 0 c = Finset.univ := by
  ext i
  simp [mem_survivor]

theorem survivor_succ {I : Type} [Fintype I] [DecidableEq I] {t : ℕ}
    (c : Coins I (t+1)) :
    survivor (t+1) c =
      survivor t (fun i j => c i j.castSucc) ∩ roundMask (fun i => c i (Fin.last t)) := by
  ext i
  simp only [Finset.mem_inter, mem_survivor, roundMask, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · intro h
    exact ⟨fun j => h j.castSucc, h (Fin.last t)⟩
  · rintro ⟨h₁,h₂⟩ j
    exact Fin.lastCases h₂ h₁ j

def coordinateKeep {t : ℕ} (row : Fin t → Bool) : Bool :=
  decide (∀ j, row j = true)

theorem coordinateKeep_eq_true {t : ℕ} (row : Fin t → Bool) :
    coordinateKeep row = true ↔ row = fun _ => true := by
  simp [coordinateKeep, funext_iff]

abbrev coordinateEvent (t : ℕ) (b : Bool) := {row : Fin t → Bool // coordinateKeep row = b}

instance (t : ℕ) : Unique (coordinateEvent t true) where
  default := ⟨fun _ => true, (coordinateKeep_eq_true _).mpr rfl⟩
  uniq r := Subtype.ext ((coordinateKeep_eq_true _).mp r.property)

theorem card_coordinate_true (t : ℕ) : Fintype.card (coordinateEvent t true) = 1 :=
  Fintype.card_unique

theorem card_coordinate_false (t : ℕ) :
    Fintype.card (coordinateEvent t false) = 2^t - 1 := by
  have h : (coordinateEvent t false) ≃
      {row : Fin t → Bool // ¬ coordinateKeep row = true} := by
    apply Equiv.subtypeEquivRight
    intro r
    cases coordinateKeep r <;> decide
  rw [Fintype.card_congr h, Fintype.card_subtype_compl, card_coordinate_true,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Each output-mask fiber is the product of its coordinate fibers. -/
def survivorFiberEquiv {I : Type} [Fintype I] [DecidableEq I]
    (t : ℕ) (s : Finset I) :
    {c : Coins I t // survivor t c = s} ≃
      ((i : I) → coordinateEvent t (decide (i ∈ s))) where
  toFun c i := ⟨c.val i, by
    have h : i ∈ survivor t c.val ↔ i ∈ s := by rw [c.property]
    simp only [coordinateKeep, ← mem_survivor c.val i]
    exact decide_eq_decide.mpr h⟩
  invFun c := ⟨fun i => (c i).val, by
    ext i
    have h := (c i).property
    simp only [coordinateKeep, decide_eq_decide] at h
    exact (mem_survivor _ _).trans h⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_survivor_fiber {I : Type} [Fintype I] [DecidableEq I]
    (t : ℕ) (s : Finset I) :
    Fintype.card {c : Coins I t // survivor t c = s} =
      ∏ i : I, if i ∈ s then 1 else 2^t - 1 := by
  rw [Fintype.card_congr (survivorFiberEquiv t s), Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : i ∈ s
  · simpa only [h, decide_true, ite_true] using card_coordinate_true t
  · simpa only [h, decide_false, ite_false] using card_coordinate_false t

/-- Exact product Bernoulli law, including probability-zero outcomes at t = 0. -/
theorem survivor_probability {I : Type} [Fintype I] [DecidableEq I]
    (t : ℕ) (s : Finset I) :
    (Fintype.card {c : Coins I t // survivor t c = s} : ℚ) /
      Fintype.card (Coins I t) =
      ∏ i : I, if i ∈ s then (1/2 : ℚ)^t else 1 - (1/2 : ℚ)^t := by
  rw [card_survivor_fiber, Fintype.card_pi, Nat.cast_prod, Nat.cast_prod,
    ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have ht : 1 ≤ (2 : ℕ)^t := Nat.one_le_pow _ _ (by decide)
  by_cases hi : i ∈ s
  · simp [hi]
  · simp only [hi, ite_false, Nat.cast_sub ht, Nat.cast_one, Nat.cast_pow,
      Nat.cast_ofNat, div_pow, one_pow]
    field_simp

theorem survivor_probability_field {I R : Type} [Fintype I] [DecidableEq I]
    [Field R] [CharZero R]
    (t : ℕ) (s : Finset I) :
    (Fintype.card {c : Coins I t // survivor t c = s} : R) /
      Fintype.card (Coins I t) =
      ∏ i : I, if i ∈ s then (1/2 : R)^t else 1 - (1/2 : R)^t := by
  rw [card_survivor_fiber, Fintype.card_pi, Nat.cast_prod, Nat.cast_prod,
    ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have ht : 1 ≤ (2 : ℕ)^t := Nat.one_le_pow _ _ (by decide)
  by_cases hi : i ∈ s
  · simp [hi]
  · simp only [hi, ite_false, Nat.cast_sub ht, Nat.cast_one, Nat.cast_pow,
      Nat.cast_ofNat, div_pow, one_pow]
    have hn : (2 : R) ≠ 0 := by exact_mod_cast (show (2 : ℕ) ≠ 0 by decide)
    field_simp [hn]

section FrozenWord

variable {I S : Type} [DecidableEq I]

/-- Freeze all outside letters to those of one fixed initial word. -/
def fillOutside (s : Finset I) (z x : I → S) : I → S :=
  fun i => if i ∈ s then x i else z i

theorem fillOutside_inter (s t : Finset I) (z x : I → S) :
    fillOutside s z (fillOutside t z x) = fillOutside (s ∩ t) z x := by
  funext i
  by_cases h : i ∈ s <;> by_cases h' : i ∈ t <;> simp [fillOutside,h,h']

/-- Sequential restrictions read the same letters as one final restriction:
the word z is sampled once, never resampled by the process. -/
def fillSequential (z : I → S) (x : I → S) : List (Finset I) → I → S
  | [] => x
  | s::ss => fillOutside s z (fillSequential z x ss)

theorem fillSequential_eq (s : Finset I) (ss : List (Finset I)) (z x : I → S) :
    fillOutside s z (fillSequential z x ss) =
      fillOutside (ss.foldl (· ∩ ·) s) z x := by
  induction ss generalizing s with
  | nil => rfl
  | cons t ts ih =>
    rw [fillSequential, fillOutside_inter, ih]
    rfl


/-- Execute the round masks in order, restoring outside coordinates to the
same initial word after each round. -/
def fillRounds [Fintype I] (z x : I → S) :
    (t : ℕ) → Coins I t → I → S
  | 0, _ => x
  | t+1, c => fillOutside (roundMask (fun i => c i (Fin.last t))) z
      (fillRounds z x t (fun i j => c i j.castSucc))

theorem fillRounds_eq [Fintype I] (z x : I → S) (t : ℕ) (c : Coins I t) :
    fillRounds z x t c = fillOutside (survivor t c) z x := by
  induction t with
  | zero =>
    funext i
    simp [fillRounds, fillOutside]
  | succ t ih =>
    rw [fillRounds, ih, fillOutside_inter, survivor_succ, Finset.inter_comm]

/-- For a zero-resampling observation process, any final removed coordinate
is observed with exactly its initially sampled letter. -/
theorem fillRounds_outside [Fintype I] (z x : I → S) (t : ℕ) (c : Coins I t)
    (i : I) (hi : i ∉ survivor t c) :
    fillRounds z x t c i = z i := by
  rw [fillRounds_eq]
  simp [fillOutside, hi]

end FrozenWord

section WordLaw

variable {I S R : Type} [Fintype I] [Fintype S] [DecidableEq I]
  [DecidableEq S] [CommSemiring R]

/-- The restriction of a product-sampled word to a fixed outside set has
exactly the product law on that outside set. -/
theorem outsideWord_productMass (s : Finset I) (w : I → S → R)
    (hw : ∀ i, ∑ a, w i a = 1) (z : {i : I // i ∉ s} → S) :
    ∑ x : I → S, (if ∀ i : {i : I // i ∉ s}, x i.val = z i then
      ∏ i, w i (x i) else 0) =
    ∏ i : I, if h : i ∉ s then w i (z ⟨i,h⟩) else 1 := by
  let F (i : I) (a : S) : R := if h : i ∉ s then
    if a = z ⟨i,h⟩ then w i a else 0 else w i a
  calc
    _ = ∑ x : I → S, ∏ i, F i (x i) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : ∀ i : {i : I // i ∉ s}, x i.val = z i
      · simp only [ite_eq_left h]
        apply Finset.prod_congr rfl
        intro i _
        by_cases ho : i ∉ s
        · simp [F, ho, h ⟨i,ho⟩]
        · simp [F, ho]
      · push Not at h
        obtain ⟨j,hj⟩ := h
        rw [ite_eq_right (fun H => hj (H j))]
        symm
        apply Finset.prod_eq_zero (Finset.mem_univ j.val)
        simp [F, j.property, hj]
    _ = ∏ i : I, ∑ a : S, F i a := (Fintype.prod_sum F).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases h : i ∉ s
      · simp [F, h, Finset.sum_ite_eq']
      · simp [F, h, hw i]

end WordLaw

/-- For independent mask coins and product-sampled letters, the joint mass of
retaining exactly s and observing outside word z factors into its two laws.
This equality does not divide by the mass of s (which can be zero). -/
theorem joint_survivor_outside_probability {I S : Type} [Fintype I] [Fintype S]
    [DecidableEq I] [DecidableEq S] (t : ℕ) (s : Finset I)
    (w : I → S → ℚ) (hw : ∀ i, ∑ a, w i a = 1)
    (z : {i : I // i ∉ s} → S) :
    (∑ c : Coins I t, ∑ x : I → S,
      if survivor t c = s ∧ (∀ i : {i : I // i ∉ s}, x i.val = z i)
      then ∏ i, w i (x i) else 0) / Fintype.card (Coins I t) =
      (∏ i : I, if i ∈ s then (1/2 : ℚ)^t else 1 - (1/2 : ℚ)^t) *
      (∏ i : I, if h : i ∉ s then w i (z ⟨i,h⟩) else 1) := by
  let m := ∏ i : I, if h : i ∉ s then w i (z ⟨i,h⟩) else 1
  have hc (c : Coins I t) :
      (∑ x : I → S,
        if survivor t c = s ∧ (∀ i : {i : I // i ∉ s}, x i.val = z i)
        then ∏ i, w i (x i) else 0) =
      if survivor t c = s then m else 0 := by
    by_cases h : survivor t c = s
    · simpa [h,m] using outsideWord_productMass s w hw z
    · simp [h]
  simp only [hc]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype,
    ← div_mul_eq_mul_div, survivor_probability]
theorem joint_survivor_outside_probability_field {I S R : Type} [Fintype I] [Fintype S]
    [Field R] [CharZero R]
    [DecidableEq I] [DecidableEq S] (t : ℕ) (s : Finset I)
    (w : I → S → R) (hw : ∀ i, ∑ a, w i a = 1)
    (z : {i : I // i ∉ s} → S) :
    (∑ c : Coins I t, ∑ x : I → S,
      if survivor t c = s ∧ (∀ i : {i : I // i ∉ s}, x i.val = z i)
      then ∏ i, w i (x i) else 0) / Fintype.card (Coins I t) =
      (∏ i : I, if i ∈ s then (1/2 : R)^t else 1 - (1/2 : R)^t) *
      (∏ i : I, if h : i ∉ s then w i (z ⟨i,h⟩) else 1) := by
  let m := ∏ i : I, if h : i ∉ s then w i (z ⟨i,h⟩) else 1
  have hc (c : Coins I t) :
      (∑ x : I → S,
        if survivor t c = s ∧ (∀ i : {i : I // i ∉ s}, x i.val = z i)
        then ∏ i, w i (x i) else 0) =
      if survivor t c = s then m else 0 := by
    by_cases h : survivor t c = s
    · simpa [h,m] using outsideWord_productMass s w hw z
    · simp [h]
  simp only [hc]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype,
    ← div_mul_eq_mul_div, survivor_probability_field]
end HalfRestriction
end Green17

#print axioms Green17.HalfRestriction.survivor_probability
#print axioms Green17.HalfRestriction.fillSequential_eq
#print axioms Green17.HalfRestriction.joint_survivor_outside_probability
#print axioms Green17.HalfRestriction.survivor_probability_field
#print axioms Green17.HalfRestriction.joint_survivor_outside_probability_field

#print axioms Green17.HalfRestriction.fillRounds_eq
