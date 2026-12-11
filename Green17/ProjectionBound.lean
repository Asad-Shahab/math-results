module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

/-! Weighted projection onto modes avoiding deleted coordinates. -/

public section

open scoped BigOperators

namespace Green17

/-- Orthogonal mode expansions obey the finite weighted Pythagorean identity. -/
theorem weighted_sq_norm_sum_orthogonal {X M : Type*}
    (s : Finset X) (m : Finset M) (w : X → ℝ) (φ : M → X → ℂ)
    (horth : ∀ a ∈ m, ∀ b ∈ m, a ≠ b →
      ∑ x ∈ s, (w x : ℂ) * (φ a x * star (φ b x)) = 0) :
    ∑ x ∈ s, w x * ‖∑ a ∈ m, φ a x‖ ^ 2 =
      ∑ a ∈ m, ∑ x ∈ s, w x * ‖φ a x‖ ^ 2 := by
  classical
  have hnorm (a : ℂ) : a * star a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.ofReal_pow]; exact Complex.mul_conj' a
  have hpoint (x : X) :
      ((w x * ‖∑ a ∈ m, φ a x‖ ^ 2 : ℝ) : ℂ) =
        ∑ a ∈ m, ∑ b ∈ m, (w x : ℂ) * (φ a x * star (φ b x)) := by
    rw [Complex.ofReal_mul, ← hnorm, star_sum, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mul_sum, Finset.mul_sum]
  have hcast :
      ((∑ x ∈ s, w x * ‖∑ a ∈ m, φ a x‖ ^ 2 : ℝ) : ℂ) =
        ((∑ a ∈ m, ∑ x ∈ s, w x * ‖φ a x‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    calc
      _ = ∑ x ∈ s, ∑ a ∈ m, ∑ b ∈ m, (w x : ℂ) * (φ a x * star (φ b x)) := by
        apply Finset.sum_congr rfl
        intro x hx
        simpa only [Complex.ofReal_mul, Complex.ofReal_pow] using hpoint x
      _ = ∑ a ∈ m, ∑ b ∈ m, ∑ x ∈ s, (w x : ℂ) * (φ a x * star (φ b x)) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.sum_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.sum_eq_single a]
        · simp only [hnorm, Complex.ofReal_pow]
        · intro b hb hba
          exact horth a ha b hb hba.symm
        · exact fun h => (h ha).elim
  exact_mod_cast hcast

/-- When deleting modes meeting a set of coordinates, the squared projection
error is bounded by the sum of the corresponding coordinate influences. -/
theorem weighted_sq_projection_error_le_influence {X M I : Type*} [DecidableEq I]
    (s : Finset X) (m : Finset M) (u : Finset I)
    (w : X → ℝ) (φ : M → X → ℂ) (support : M → Finset I)
    (hw : ∀ x ∈ s, 0 ≤ w x)
    (horth : ∀ a ∈ m, ∀ b ∈ m, a ≠ b →
      ∑ x ∈ s, (w x : ℂ) * (φ a x * star (φ b x)) = 0) :
    ∑ x ∈ s, w x * ‖(∑ a ∈ m, φ a x) -
        ∑ a ∈ m.filter (fun a => Disjoint u (support a)), φ a x‖ ^ 2 ≤
      ∑ i ∈ u, ∑ a ∈ m, if i ∈ support a then
        ∑ x ∈ s, w x * ‖φ a x‖ ^ 2 else 0 := by
  classical
  let lost := m.filter (fun a => ¬Disjoint u (support a))
  let mass (a : M) := ∑ x ∈ s, w x * ‖φ a x‖ ^ 2
  have he (x : X) :
      (∑ a ∈ m, φ a x) - ∑ a ∈ m.filter (fun a => Disjoint u (support a)), φ a x =
        ∑ a ∈ lost, φ a x := by
    have h := Finset.sum_filter_add_sum_filter_not m (fun a => Disjoint u (support a))
      (fun a => φ a x)
    rw [← h]
    exact add_sub_cancel_left _ _
  simp only [he]
  rw [weighted_sq_norm_sum_orthogonal s lost w φ
    (fun a ha b hb hne => horth a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hne)]
  change (∑ a ∈ lost, mass a) ≤ ∑ i ∈ u, ∑ a ∈ m, if i ∈ support a then mass a else 0
  rw [show (∑ i ∈ u, ∑ a ∈ m, if i ∈ support a then mass a else 0) =
      ∑ a ∈ m, ∑ i ∈ u, if i ∈ support a then mass a else 0 from Finset.sum_comm]
  rw [Finset.sum_filter]
  have hm (a : M) : 0 ≤ mass a :=
    Finset.sum_nonneg fun x hx => mul_nonneg (hw x hx) (sq_nonneg _)
  apply Finset.sum_le_sum
  intro a ha
  by_cases hd : Disjoint u (support a)
  · simp only [not_true_eq_false, hd, ite_false]
    exact Finset.sum_nonneg (fun i hi => by split <;> simp_all)
  · simp only [hd, not_false_eq_true, ite_true]
    rw [Finset.disjoint_left] at hd
    push Not at hd
    obtain ⟨i, hi, his⟩ := hd
    have hsingle := Finset.single_le_sum (s := u)
      (f := fun j => if j ∈ support a then mass a else 0)
      (fun j hj => by split <;> simp_all [hm a]) hi
    simpa [his] using hsingle


/-- The weighted Cauchy–Schwarz inequality converts pointwise Lipschitz control
of a bounded phase test into a square-root error. Here d may be the Euclidean
distance between simultaneous finite vectors of features. -/
theorem norm_weighted_phase_test_sub_le_sqrt {X : Type*}
    (s : Finset X) (w d : X → ℝ) (phase f g : X → ℂ)
    (hw : ∀ x ∈ s, 0 ≤ w x) (hs : ∑ x ∈ s, w x = 1)
    (hp : ∀ x ∈ s, ‖phase x‖ ≤ 1)
    (C : ℝ) (hC : 0 ≤ C)
    (hLip : ∀ x ∈ s, ‖f x - g x‖ ≤ C * d x) :
    ‖(∑ x ∈ s, ((w x : ℂ) * phase x) * f x) -
        ∑ x ∈ s, ((w x : ℂ) * phase x) * g x‖ ≤
      C * Real.sqrt (∑ x ∈ s, w x * (d x) ^ 2) := by
  rw [← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  have hwsq (x : X) (hx : x ∈ s) : (Real.sqrt (w x)) ^ 2 = w x :=
    Real.sq_sqrt (hw x hx)
  have h1 : (∑ x ∈ s, Real.sqrt (w x) * (Real.sqrt (w x) * d x)) =
      ∑ x ∈ s, w x * d x := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [← mul_assoc, ← pow_two, hwsq x hx]
  have h2 : (∑ x ∈ s, (Real.sqrt (w x) * d x) ^ 2) =
      ∑ x ∈ s, w x * (d x) ^ 2 := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [mul_pow, hwsq x hx]
  have h3 : (∑ x ∈ s, (Real.sqrt (w x)) ^ 2) = 1 := by
    rw [← hs]
    exact Finset.sum_congr rfl hwsq
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt s (fun x => Real.sqrt (w x))
    (fun x => Real.sqrt (w x) * d x)
  rw [h1, h2, h3, Real.sqrt_one, one_mul] at hcs
  calc
    _ ≤ ∑ x ∈ s, ‖((w x : ℂ) * phase x) * (f x - g x)‖ := norm_sum_le _ _
    _ ≤ ∑ x ∈ s, w x * (C * d x) := by
      apply Finset.sum_le_sum
      intro x hx
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw x hx)]
      calc
        _ ≤ w x * ‖f x - g x‖ :=
          mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hw x hx) (hp x hx)) (norm_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_left (hLip x hx) (hw x hx)
    _ = C * ∑ x ∈ s, w x * d x := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcs hC



/-- A retained mode depends only on undeleted coordinates, so their entire
sum does as well. -/
theorem sum_avoiding_modes_eq_of_eq_off_deleted {I S M : Type*} [DecidableEq I]
    (m : Finset M) (u : Finset I) (support : M → Finset I)
    (φ : M → (I → S) → ℂ)
    (hmode : ∀ a ∈ m, ∀ x y, (∀ i ∈ support a, x i = y i) → φ a x = φ a y)
    (x y : I → S) (hxy : ∀ i ∉ u, x i = y i) :
    (∑ a ∈ m.filter (fun a => Disjoint u (support a)), φ a x) =
      ∑ a ∈ m.filter (fun a => Disjoint u (support a)), φ a y := by
  classical
  apply Finset.sum_congr rfl
  intro a ha
  obtain ⟨ham, hdis⟩ := Finset.mem_filter.mp ha
  apply hmode a ham x y
  intro i hi
  exact hxy i (fun hui => (Finset.disjoint_left.mp hdis) hui hi)

/-- The total influence is the sum of support cardinalities times the corresponding
mode masses, when all the possible coordinates are included. -/
theorem sum_coordinate_influence_eq {I M : Type*} [DecidableEq I] [Fintype I]
    (m : Finset M) (support : M → Finset I) (mass : M → ℝ) :
    (∑ i : I, ∑ a ∈ m, if i ∈ support a then mass a else 0) =
      ∑ a ∈ m, (support a).card * mass a := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  rw [← Finset.sum_filter]
  simp [Finset.sum_const, nsmul_eq_mul]

/-- A true degree bound and a bound on the total squared mode mass give a
dimension-independent total influence budget. -/
theorem sum_coordinate_influence_le_of_degree {I M : Type*} [DecidableEq I] [Fintype I]
    (m : Finset M) (support : M → Finset I) (mass : M → ℝ) (D : ℕ)
    (hm : ∀ a ∈ m, 0 ≤ mass a) (hD : ∀ a ∈ m, (support a).card ≤ D) :
    (∑ i : I, ∑ a ∈ m, if i ∈ support a then mass a else 0) ≤
      D * (∑ a ∈ m, mass a) := by
  rw [sum_coordinate_influence_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun a ha =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hD a ha)) (hm a ha)


end Green17
