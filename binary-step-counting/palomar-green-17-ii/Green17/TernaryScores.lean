module

public import Green17.TensorScores
public import Mathlib.Data.Fin.Basic

/-! Concrete rational score basis for the three-symbol, binary-step law. -/

public section

open Filter
open scoped BigOperators Topology

namespace Green17

/-- Local atom: one of three starting symbols and an independent binary step. -/
abbrev TernaryAtom := Fin 3 × Bool

/-- The symbol read in a chosen role of the local ordered progression. -/
@[expose] def ternaryRole (j : Fin 3) (a : TernaryAtom) : Fin 3 :=
  a.1 + if a.2 then j else 0

/-- Uniform marginal score family: the constant and two orthogonal contrasts. -/
def ternaryScore (k x : Fin 3) : ℂ :=
  if k = 0 then 1 else
    if k = 1 then if x = 0 then 1 else if x = 1 then -1 else 0
    else if x = 2 then -2 else 1

/-- Weighted dual contrasts, chosen so that the score matrix times its dual
transpose is exactly the identity. -/
noncomputable def ternaryDual (k x : Fin 3) : ℂ :=
  ternaryScore k x / (if k = 0 then 3 else if k = 1 then 2 else 6)

/-- Probability of each true local atom. -/
@[expose] noncomputable def ternaryWeight (_ : TernaryAtom) : ℝ := 1 / 6

theorem ternaryWeight_nonneg (a : TernaryAtom) : 0 ≤ ternaryWeight a := by
  norm_num [ternaryWeight]

theorem sum_ternaryWeight : ∑ a : TernaryAtom, ternaryWeight a = 1 := by
  rw [Fintype.sum_prod_type]
  norm_num [ternaryWeight, Fin.sum_univ_three, Fintype.sum_bool]

theorem ternaryScore_zero (x : Fin 3) : ternaryScore 0 x = 1 := by
  simp [ternaryScore]

/-- Exact one-site expansion identity for the rational primal-dual basis. -/
theorem ternary_score_dual_complete (x y : Fin 3) :
    ∑ k : Fin 3, ternaryScore k x * ternaryDual k y =
      if x = y then 1 else 0 := by
  fin_cases x <;> fin_cases y <;>
    norm_num [Fin.sum_univ_three, ternaryScore, ternaryDual]

/-- The three coordinate contrasts are orthogonal after pullback along any role
of the actual binary-step joint atom. -/
theorem ternary_role_score_orthogonal (j k l : Fin 3) (hkl : k ≠ l) :
    ∑ a : TernaryAtom, (ternaryWeight a : ℂ) *
      (ternaryScore k (ternaryRole j a) * star (ternaryScore l (ternaryRole j a))) = 0 := by
  rw [Fintype.sum_prod_type]
  fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [Fin.sum_univ_three, Fintype.sum_bool, ternaryWeight,
      ternaryScore, ternaryRole, Complex.star_def, map_ofNat] at *


/-- A degree bound refers to the actual tensor coefficients of the explicit
ternary score basis, not just an abstract influence budget. -/
@[expose] def TernaryScoreDegreeLE {n : ℕ} (D : ℕ) (f : (Fin n → Fin 3) → ℂ) : Prop :=
  ∀ k : Fin n → Fin 3, D < (scoreSupport 0 k).card →
    tensorScoreCoeff (fun _ => ternaryDual) f k = 0

/-- Pull a marginal ternary score mode back to a complete binary-step tuple. -/
@[expose] noncomputable def ternaryPullbackMode {n : ℕ} (j : Fin 3)
    (f : (Fin n → Fin 3) → ℂ) (k : Fin n → Fin 3) (x : Fin n → TernaryAtom) : ℂ :=
  tensorScoreMode (fun _ => ternaryScore) (fun _ => ternaryDual) (fun _ => ternaryRole j) f k x

theorem ternaryPullbackMode_orthogonal {n : ℕ} (j : Fin 3)
    (f : (Fin n → Fin 3) → ℂ) (k l : Fin n → Fin 3) (hne : k ≠ l) :
    ∑ x : Fin n → TernaryAtom, (coordinateProductWeight (fun _ => ternaryWeight) x : ℂ) *
      (ternaryPullbackMode j f k x * star (ternaryPullbackMode j f l x)) = 0 :=
  tensorScoreMode_orthogonal _ _ _ _ _ (fun _ => ternary_role_score_orthogonal j) _ _ hne

theorem ternaryPullbackMode_eq_of_agree {n : ℕ} (j : Fin 3)
    (f : (Fin n → Fin 3) → ℂ) (k : Fin n → Fin 3) (x y : Fin n → TernaryAtom)
    (hxy : ∀ i ∈ scoreSupport 0 k, x i = y i) :
    ternaryPullbackMode j f k x = ternaryPullbackMode j f k y :=
  tensorScoreMode_depends_on_support _ _ _ _ _ (fun _ => ternaryScore_zero) _ _ _ hxy

/-- The degree cutoff represents the full pulled-back function when all its
higher-degree coefficients vanish. -/
theorem sum_ternaryPullbackMode_degree {n : ℕ} (D : ℕ) (j : Fin 3)
    (f : (Fin n → Fin 3) → ℂ) (hf : TernaryScoreDegreeLE D f) (x : Fin n → TernaryAtom) :
    ∑ k ∈ (Finset.univ : Finset (Fin n → Fin 3)).filter
      (fun k => (scoreSupport 0 k).card ≤ D), ternaryPullbackMode j f k x =
        f (fun i => ternaryRole j (x i)) := by
  classical
  calc
    _ = ∑ k : Fin n → Fin 3, ternaryPullbackMode j f k x := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro k _ hk
      unfold ternaryPullbackMode tensorScoreMode
      rw [hf k (by simpa using hk), zero_mul]
    _ = _ := sum_tensorScoreMode_eq _ _ _ _ (fun _ => ternary_score_dual_complete) _



/-- On the actual ternary/binary-step joint law, a nonresonant product phase
decouples from every bounded Euclidean-Lipschitz test of a fixed finite list
of marginal bounded-degree features. The norm budget is stated on the joint
atom law; the choice of role may differ among features. -/
theorem ternary_mixed_moment_tendsto_zero {J : Type*} [Fintype J]
    (F : Filter ℕ) (N : ℕ → ℕ) (roles : J → Fin 3)
    (z : (n : ℕ) → Fin (N n) → TernaryAtom → ℂ)
    (f : (n : ℕ) → J → (Fin (N n) → Fin 3) → ℂ)
    (D : ℕ) (hD : ∀ n j, TernaryScoreDegreeLE D (f n j))
    (G : (J → ℂ) → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hz : ∀ n i a, ‖z n i a‖ ≤ 1) (hG : ∀ v, ‖G v‖ ≤ 1)
    (hLip : ∀ a b, ‖G a - G b‖ ≤ C * Real.sqrt (∑ j, ‖a j - b j‖ ^ 2))
    (hescape : Tendsto (fun n => ∑ i, (1 -
      ‖∑ a : TernaryAtom, (ternaryWeight a : ℂ) * z n i a‖)) F atTop)
    (B : ℝ) (hbudget : ∀ᶠ n in F, (∑ j, ∑ x : Fin (N n) → TernaryAtom,
      coordinateProductWeight (fun _ => ternaryWeight) x *
        ‖f n j (fun i => ternaryRole (roles j) (x i))‖ ^ 2) ≤ B) :
    Tendsto (fun n => ∑ x : Fin (N n) → TernaryAtom,
      ((coordinateProductWeight (fun _ => ternaryWeight) x : ℂ) *
        coordinateProductPhase (z n) x) *
      G (fun j => f n j (fun i => ternaryRole (roles j) (x i)))) F (𝓝 0) := by
  classical
  let sup (n : ℕ) (_ : J) (a : Fin (N n) → Fin 3) := scoreSupport 0 a
  let m (n : ℕ) (_ : J) : Finset (Fin (N n) → Fin 3) :=
    ((Finset.univ : Finset (Fin (N n) → Fin 3)).filter
      (fun k => (scoreSupport 0 k).card ≤ D))
  let w (n : ℕ) : Fin (N n) → TernaryAtom → ℝ := fun _ => ternaryWeight
  let md (n : ℕ) (j : J) := ternaryPullbackMode (roles j) (f n j)
  have hs (n : ℕ) (j : J) (x : Fin (N n) → TernaryAtom) :
      (∑ a ∈ m n j, md n j a x) = f n j (fun i => ternaryRole (roles j) (x i)) :=
    sum_ternaryPullbackMode_degree D (roles j) (f n j) (hD n j) x
  have ho (n : ℕ) (j : J) (a : Fin (N n) → Fin 3) (_ha : a ∈ m n j)
      (b : Fin (N n) → Fin 3) (_hb : b ∈ m n j) (hne : a ≠ b) :
      ∑ x : Fin (N n) → TernaryAtom, (coordinateProductWeight (w n) x : ℂ) *
        (md n j a x * star (md n j b x)) = 0 :=
    ternaryPullbackMode_orthogonal (roles j) (f n j) a b hne
  have hsup (n : ℕ) (j : J) (a : Fin (N n) → Fin 3) (ha : a ∈ m n j) :
      (sup n j a).card ≤ D := (Finset.mem_filter.mp ha).2
  have hB : ∀ᶠ n in F, (∑ i, mixedCoordinateInfluence (w n) (m n) (md n) (sup n) i) ≤
      (D : ℝ) * B := by
    filter_upwards [hbudget] with n hn
    have hbase := mixed_coordinate_influence_budget (w n) (m n) (md n) (sup n) D
      (fun _ => ternaryWeight_nonneg) (hsup n)
    refine hbase.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    calc
      _ = ∑ j, ∑ x : Fin (N n) → TernaryAtom, coordinateProductWeight (w n) x *
        ‖f n j (fun i => ternaryRole (roles j) (x i))‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro j hj
        simpa only [hs n j] using
          (weighted_sq_norm_sum_orthogonal Finset.univ (m n j) (coordinateProductWeight (w n))
            (md n j) (ho n j)).symm
      _ ≤ _ := hn
  let d (n : ℕ) (i : Fin (N n)) := 1 - ‖∑ a : TernaryAtom, (w n i a : ℂ) * z n i a‖
  let infl (n : ℕ) := mixedCoordinateInfluence (w n) (m n) (md n) (sup n)
  have h_nonneg (n : ℕ) (i : Fin (N n)) : 0 ≤ d n i := by
    apply sub_nonneg.mpr
    calc
      _ ≤ ∑ a, ‖(w n i a : ℂ) * z n i a‖ := norm_sum_le _ _
      _ ≤ ∑ a, w n i a := by
        apply Finset.sum_le_sum
        intro a ha
        have hw : 0 ≤ w n i a := ternaryWeight_nonneg a
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
        exact mul_le_of_le_one_right hw (hz n i a)
      _ = 1 := sum_ternaryWeight
  have h_le_one (n : ℕ) (i : Fin (N n)) : d n i ≤ 1 :=
    sub_le_self _ (norm_nonneg _)
  have h_infl_nonneg (n : ℕ) (i : Fin (N n)) : 0 ≤ infl n i := by
    unfold infl mixedCoordinateInfluence
    apply Finset.sum_nonneg
    intro j hj
    apply Finset.sum_nonneg
    intro a ha
    split
    · exact Finset.sum_nonneg fun x _ => mul_nonneg
        (Finset.prod_nonneg fun k _ => ternaryWeight_nonneg (x k)) (sq_nonneg _)
    · exact le_refl 0
  have hh := tendsto_zero_of_coordinate_deletion_bound F N d infl h_nonneg h_le_one
    h_infl_nonneg hescape ((D : ℝ) * B) hB
    (fun n => tensorMixedMoment (w n) (z n) (m n) (md n) G) C hC
    (fun n u => norm_tensor_mixed_moment_le_deleted (w n) (z n) (m n) (md n)
      (sup n) u G C hC (fun _ => ternaryWeight_nonneg) (fun _ => sum_ternaryWeight)
      (hz n) hG hLip (ho n)
      (fun j a _ x y hxy => ternaryPullbackMode_eq_of_agree (roles j) (f n j) a x y hxy))
  simpa only [tensorMixedMoment, hs] using hh


end Green17
