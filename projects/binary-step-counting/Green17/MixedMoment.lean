module

public import Green17.TensorDeletion
public import Green17.ProjectionBound

/-! A finite mixed phase/test moment estimate and its nonresonant limit. -/

public section

open Filter
open scoped BigOperators Topology

namespace Green17

/-- Weight of a full coordinate vector under a finite product law. -/
@[expose] noncomputable def coordinateProductWeight {I S : Type*} [Fintype I]
    (w : I → S → ℝ) (x : I → S) : ℝ :=
  ∏ i, w i (x i)

/-- Unit phase on the tensor product, independent of the chosen weight. -/
@[expose] noncomputable def coordinateProductPhase {I S : Type*} [Fintype I]
    (z : I → S → ℂ) (x : I → S) : ℂ :=
  ∏ i, z i (x i)

/-- The contribution of coordinate i to all the output features' influences. -/
@[expose] noncomputable def mixedCoordinateInfluence {I S J M : Type*}
    [Fintype I] [Fintype S] [Fintype J] [DecidableEq I]
    (w : I → S → ℝ) (m : J → Finset M)
    (φ : J → M → (I → S) → ℂ) (support : J → M → Finset I) (i : I) : ℝ :=
  ∑ j, ∑ a ∈ m j, if i ∈ support j a then
    ∑ x : I → S, coordinateProductWeight w x * ‖φ j a x‖ ^ 2 else 0

/-- The phase-weighted mean of a bounded test of the mode sums. -/
@[expose] noncomputable def tensorMixedMoment {I S J M : Type*}
    [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (z : I → S → ℂ) (m : J → Finset M)
    (φ : J → M → (I → S) → ℂ) (G : (J → ℂ) → ℂ) : ℂ :=
  ∑ x : I → S, ((coordinateProductWeight w x : ℂ) * coordinateProductPhase z x) *
    G (fun j => ∑ a ∈ m j, φ j a x)

/-- For any selected coordinate set, the mixed moment is bounded by the
Lipschitz test error from deleting modes plus the independent phase decay. -/
theorem norm_tensor_mixed_moment_le_deleted {I S J M : Type*}
    [Fintype I] [DecidableEq I] [Fintype S] [Nonempty S] [Fintype J]
    (w : I → S → ℝ) (z : I → S → ℂ) (m : J → Finset M)
    (φ : J → M → (I → S) → ℂ) (support : J → M → Finset I) (u : Finset I)
    (G : (J → ℂ) → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hw0 : ∀ i s, 0 ≤ w i s) (hw1 : ∀ i, ∑ s, w i s = 1)
    (hz : ∀ i s, ‖z i s‖ ≤ 1) (hG : ∀ v, ‖G v‖ ≤ 1)
    (hLip : ∀ a b, ‖G a - G b‖ ≤ C * Real.sqrt (∑ j, ‖a j - b j‖ ^ 2))
    (horth : ∀ j a, a ∈ m j → ∀ b, b ∈ m j → a ≠ b →
      ∑ x : I → S, (coordinateProductWeight w x : ℂ) *
        (φ j a x * star (φ j b x)) = 0)
    (hmode : ∀ j a, a ∈ m j → ∀ x y : I → S,
      (∀ i ∈ support j a, x i = y i) → φ j a x = φ j a y) :
    ‖tensorMixedMoment w z m φ G‖ ≤
      C * Real.sqrt (∑ i ∈ u, mixedCoordinateInfluence w m φ support i) +
      Real.exp (-(∑ i ∈ u, (1 - ‖∑ s, (w i s : ℂ) * z i s‖))) := by
  classical
  let W := coordinateProductWeight w
  let Z := coordinateProductPhase z
  let X := I → S
  let Y := {i : I // i ∉ u} → S
  let orig (x : X) (j : J) := ∑ a ∈ m j, φ j a x
  let proj (x : X) (j : J) := ∑ a ∈ (m j).filter (fun a => Disjoint u (support j a)), φ j a x
  let extend (y : Y) (i : I) := if h : i ∉ u then y ⟨i, h⟩ else Classical.choice ‹Nonempty S›
  let Psi (y : Y) := G (proj (extend y))
  let d (x : X) := Real.sqrt (∑ j, ‖orig x j - proj x j‖ ^ 2)
  let Iu := ∑ i ∈ u, mixedCoordinateInfluence w m φ support i
  have hw0' (x : X) : 0 ≤ W x := Finset.prod_nonneg fun i _ => hw0 i (x i)
  have hw1' : ∑ x : X, W x = 1 := by
    dsimp [W, coordinateProductWeight]
    rw [← Fintype.prod_sum]
    simp [hw1]
  have hZ (x : X) : ‖Z x‖ ≤ 1 := by
    dsimp [Z, coordinateProductPhase]
    rw [Complex.norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hz i (x i))
  have hL := norm_weighted_phase_test_sub_le_sqrt
    (Finset.univ : Finset X) W d Z (fun x => G (orig x)) (fun x => G (proj x))
    (fun x _ => hw0' x) hw1' (fun x _ => hZ x) C hC (fun x _ => hLip _ _)
  have hsumD : (∑ x : X, W x * (d x) ^ 2) ≤ Iu := by
    have hpoint (x : X) : (d x) ^ 2 = ∑ j, ‖orig x j - proj x j‖ ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    simp_rw [hpoint, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ j, ∑ i ∈ u, ∑ a ∈ m j, if i ∈ support j a then
        ∑ x : X, W x * ‖φ j a x‖ ^ 2 else 0 := by
        apply Finset.sum_le_sum
        intro j hj
        exact weighted_sq_projection_error_le_influence
          Finset.univ (m j) u W (φ j) (support j)
          (fun x _ => hw0' x) (fun a ha b hb hne => horth j a ha b hb hne)
      _ = Iu := by unfold Iu mixedCoordinateInfluence; apply Finset.sum_comm
  have hind (x : X) (j : J) : proj (extend (fun i => x i)) j = proj x j := by
    apply sum_avoiding_modes_eq_of_eq_off_deleted (m j) u (support j) (φ j)
      (fun a ha x y hxy => hmode j a ha x y hxy)
    intro i hi
    simp [extend, hi]
  have htest (x : X) : Psi (fun i => x i) = G (proj x) := by
    unfold Psi
    exact congrArg G (funext (hind x))
  let T := ∑ x : X, ((W x : ℂ) * Z x) * G (proj x)
  have hT : ‖T‖ ≤ Real.exp (-(∑ i ∈ u, (1 - ‖∑ s, (w i s : ℂ) * z i s‖))) := by
    have ht := norm_tensor_phase_test_off_deleted_le u w z Psi hw0 hw1 hz (fun _ => hG _)
    simp_rw [htest, Finset.prod_mul_distrib] at ht
    exact_mod_cast ht
  have hjoin :
      tensorMixedMoment w z m φ G =
        (tensorMixedMoment w z m φ G - T) + T := (sub_add_cancel _ _).symm
  nth_rw 1 [hjoin]
  exact (norm_add_le _ _).trans (add_le_add
    (hL.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsumD) hC)) hT)


/-- The total influence budget for any finite family of bounded-degree feature
expansions is at most the degree times its total squared mode mass. -/
theorem mixed_coordinate_influence_budget {I S J M : Type*}
    [Fintype I] [DecidableEq I] [Fintype S] [Fintype J]
    (w : I → S → ℝ) (m : J → Finset M) (φ : J → M → (I → S) → ℂ)
    (support : J → M → Finset I) (D : ℕ)
    (hw0 : ∀ i s, 0 ≤ w i s)
    (hD : ∀ j a, a ∈ m j → (support j a).card ≤ D) :
    (∑ i, mixedCoordinateInfluence w m φ support i) ≤
      (D : ℝ) * ∑ j, ∑ a ∈ m j, ∑ x : I → S,
        coordinateProductWeight w x * ‖φ j a x‖ ^ 2 := by
  unfold mixedCoordinateInfluence
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  exact sum_coordinate_influence_le_of_degree (m j) (support j)
    (fun a => ∑ x : I → S, coordinateProductWeight w x * ‖φ j a x‖ ^ 2)
    D (fun a _ => Finset.sum_nonneg fun x _ => mul_nonneg
      (Finset.prod_nonneg fun i _ => hw0 i (x i)) (sq_nonneg _)) (hD j)

/-- Mixed moments with any bounded Lipschitz test of an influence-budgeted
orthogonal feature family vanish when the phase deficit escapes. The
alphabet can be the complete local joint atom space. -/
theorem tensor_mixed_moment_tendsto_zero
    {S J M : Type*} [Fintype S] [Nonempty S] [Fintype J]
    (F : Filter ℕ) (N : ℕ → ℕ)
    (w : (n : ℕ) → Fin (N n) → S → ℝ) (z : (n : ℕ) → Fin (N n) → S → ℂ)
    (m : ℕ → J → Finset M) (φ : (n : ℕ) → J → M → (Fin (N n) → S) → ℂ)
    (support : (n : ℕ) → J → M → Finset (Fin (N n)))
    (G : (J → ℂ) → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hw0 : ∀ n i s, 0 ≤ w n i s) (hw1 : ∀ n i, ∑ s, w n i s = 1)
    (hz : ∀ n i s, ‖z n i s‖ ≤ 1) (hG : ∀ v, ‖G v‖ ≤ 1)
    (hLip : ∀ a b, ‖G a - G b‖ ≤ C * Real.sqrt (∑ j, ‖a j - b j‖ ^ 2))
    (horth : ∀ n j a, a ∈ m n j → ∀ b, b ∈ m n j → a ≠ b →
      ∑ x : Fin (N n) → S, (coordinateProductWeight (w n) x : ℂ) *
        (φ n j a x * star (φ n j b x)) = 0)
    (hmode : ∀ n j a, a ∈ m n j → ∀ x y : Fin (N n) → S,
      (∀ i ∈ support n j a, x i = y i) → φ n j a x = φ n j a y)
    (hescape : Tendsto (fun n => ∑ i, (1 - ‖∑ s, (w n i s : ℂ) * z n i s‖)) F atTop)
    (B : ℝ) (hbudget : ∀ᶠ n in F, (∑ i, mixedCoordinateInfluence (w n) (m n)
      (φ n) (support n) i) ≤ B) :
    Tendsto (fun n => tensorMixedMoment (w n) (z n) (m n) (φ n) G) F (𝓝 0) := by
  let d (n : ℕ) (i : Fin (N n)) := 1 - ‖∑ s, (w n i s : ℂ) * z n i s‖
  let infl (n : ℕ) := mixedCoordinateInfluence (w n) (m n) (φ n) (support n)
  have hd0 (n : ℕ) (i : Fin (N n)) : 0 ≤ d n i := by
    apply sub_nonneg.mpr
    calc
      _ ≤ ∑ s, ‖(w n i s : ℂ) * z n i s‖ := norm_sum_le _ _
      _ ≤ ∑ s, w n i s := by
        apply Finset.sum_le_sum
        intro s hs
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw0 n i s)]
        exact mul_le_of_le_one_right (hw0 n i s) (hz n i s)
      _ = 1 := hw1 n i
  have hd1 (n : ℕ) (i : Fin (N n)) : d n i ≤ 1 :=
    sub_le_self _ (norm_nonneg _)
  have hinfl (n : ℕ) (i : Fin (N n)) : 0 ≤ infl n i := by
    unfold infl mixedCoordinateInfluence
    apply Finset.sum_nonneg
    intro j hj
    apply Finset.sum_nonneg
    intro a ha
    split
    · exact Finset.sum_nonneg fun x _ => mul_nonneg
        (Finset.prod_nonneg fun k _ => hw0 n k (x k)) (sq_nonneg _)
    · exact le_refl 0
  exact tendsto_zero_of_coordinate_deletion_bound F N d infl hd0 hd1 hinfl hescape B hbudget
    _ C hC (fun n u => norm_tensor_mixed_moment_le_deleted
      (w n) (z n) (m n) (φ n) (support n) u G C hC (hw0 n) (hw1 n) (hz n)
      hG hLip (horth n) (hmode n))


end Green17
