module
public import Green17.HilbertUltraAdjoints
public import Green17.HilbertUltraRepresentatives
public import Mathlib.Analysis.InnerProductSpace.Adjoint

public section
open Filter
open scoped InnerProductSpace
namespace Green17.HilbertUltra

variable (E : ℕ → Type*) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)

include hU
/-- Uniformly bounded coordinate maps with equal actions have equal lifts. -/
theorem limitOperator_congr
    (T S : ∀ i, E i →L[ℝ] E i) (C D : ℝ)
    (hT : ∀ i, ‖T i‖ ≤ C) (hS : ∀ i, ‖S i‖ ≤ D) (h : ∀ i x, T i x = S i x) :
    limitOperator E E U T C hT = limitOperator E E U S D hS := by
  ext v
  obtain ⟨a,rfl⟩ := familyClass_surjective E U hU v
  rw [limitOperator_familyClass,limitOperator_familyClass]
  congr 1
  apply Subtype.ext
  exact funext fun i => h i (a.val i)

theorem limitOperator_identity
    (S : ∀ i, E i →L[ℝ] E i) (C : ℝ) (hS : ∀ i, ‖S i‖ ≤ C)
    (h : ∀ i x, S i x = x) :
    limitOperator E E U S C hS = 1 := by
  ext v
  obtain ⟨a,rfl⟩ := familyClass_surjective E U hU v
  rw [limitOperator_familyClass]
  change familyClass E U (mapFamily E E S C hS a) = familyClass E U a
  congr 1
  apply Subtype.ext
  exact funext fun i => h i (a.val i)

theorem limitOperator_mul
    (T S R : ∀ i, E i →L[ℝ] E i) (C D F : ℝ)
    (hT : ∀ i, ‖T i‖ ≤ C) (hS : ∀ i, ‖S i‖ ≤ D) (hR : ∀ i, ‖R i‖ ≤ F)
    (h : ∀ i x, R i x = T i (S i x)) :
    limitOperator E E U R F hR =
      limitOperator E E U T C hT * limitOperator E E U S D hS := by
  ext v
  obtain ⟨a,rfl⟩ := familyClass_surjective E U hU v
  change limitOperator E E U R F hR (familyClass E U a) =
    limitOperator E E U T C hT (limitOperator E E U S D hS (familyClass E U a))
  rw [limitOperator_familyClass,limitOperator_familyClass,limitOperator_familyClass]
  congr 1
  apply Subtype.ext
  exact funext fun i => h i (a.val i)

theorem limitOperator_pow_of_bound
    (T : ∀ i, E i →L[ℝ] E i) (C : ℝ) (hT : ∀ i, ‖T i‖ ≤ C)
    (D : ℕ → ℝ) (hPow : ∀ k i, ‖(T i)^k‖ ≤ D k) (k : ℕ) :
    (limitOperator E E U T C hT)^k =
      limitOperator E E U (fun i => (T i)^k) (D k) (hPow k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    symm
    exact limitOperator_identity E U hU _ _ _ (fun i x => by simp)
  | succ k ih =>
    rw [pow_succ',ih]
    symm
    exact limitOperator_mul E U hU T (fun i => (T i)^k) _
      C (D k) (D (k+1)) hT (hPow k) (hPow (k+1)) (fun i x => by rw [pow_succ']; rfl)

omit hU

variable [∀ i, CompleteSpace (E i)]
theorem limitOperator_adjoint_of_pointwise
    (T S : ∀ i, E i →L[ℝ] E i) (C D : ℝ)
    (hT : ∀ i, ‖T i‖ ≤ C) (hS : ∀ i, ‖S i‖ ≤ D)
    (h : ∀ i, (T i).adjoint = S i) :
    (limitOperator E E U T C hT).adjoint = limitOperator E E U S D hS := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
  intro y x
  calc
    _ = ⟪x,limitOperator E E U S D hS y⟫_ℝ := real_inner_comm _ _
    _ = ⟪limitOperator E E U T C hT x,y⟫_ℝ :=
      (limitOperator_adjoint_pair E E U T S C D hT hS
        (fun i a b => by rw [← h i]; exact ((T i).adjoint_inner_right a b).symm) x y).symm
    _ = ⟪y,limitOperator E E U T C hT x⟫_ℝ := real_inner_comm y (limitOperator E E U T C hT x)

#print axioms limitOperator_pow_of_bound
#print axioms limitOperator_adjoint_of_pointwise
end Green17.HilbertUltra
