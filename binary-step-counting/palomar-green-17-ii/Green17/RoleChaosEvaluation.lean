module
public import Green17.RoleChaosColumn
public import Green17.UniformGradedChaos

public section
open MeasureTheory Matrix WithLp
open scoped BigOperators
namespace Green17.SymmetricChaos
open HermiteProduct

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem chaos_identityWordColumn {d : ℕ} (w : Fin d → A) (x : A → ℝ) :
    chaos (fun u => wordTensor (1 : Matrix A A ℝ) d u w) x = raw (multiplicity w) x := by
  rw [wordTensor_one]
  classical
  simp [chaos,Matrix.one_apply,Finset.sum_ite_eq']

theorem chaos_wordTensor_column {d : ℕ} (M : Matrix B A ℝ) (hM : Mᵀ * M = 1)
    (w : Fin d → A) (x : B → ℝ) :
    chaos (fun u => wordTensor M d u w) x = raw (multiplicity w) (Mᵀ *ᵥ x) := by
  rw [← chaos_identityWordColumn w (Mᵀ *ᵥ x)]
  have he1 := congrFun (chaos_slotProduct d (fun i b => M b (w i))) x
  have he2 := congrFun (chaos_slotProduct d (fun i a => (1 : Matrix A A ℝ) a (w i))) (Mᵀ *ᵥ x)
  change chaos (fun u => wordTensor M d u w) x = _ at he1
  change chaos (fun u => wordTensor (1 : Matrix A A ℝ) d u w) (Mᵀ *ᵥ x) = _ at he2
  rw [he1,he2]
  congr 1
  · funext i j
    calc
      _ = (Mᵀ * M) (w i) (w j) := rfl
      _ = (1 : Matrix A A ℝ) (w i) (w j) := by rw [hM]
      _ = ((1 : Matrix A A ℝ)ᵀ * (1 : Matrix A A ℝ)) (w i) (w j) := by simp
      _ = _ := rfl
  · funext i
    change (Mᵀ *ᵥ x) (w i) =
      (∑ k, (1 : Matrix A A ℝ) k (w i) * (Mᵀ *ᵥ x) k)
    simp [Matrix.one_apply,Finset.sum_ite_eq']

/-- The transported coefficients evaluate exactly at the projected Gaussian
coordinate. This is pointwise, including for a rectangular role embedding. -/
theorem chaos_wordTensor_mulVec {d : ℕ} (M : Matrix B A ℝ) (hM : Mᵀ * M = 1)
    (a : (Fin d → A) → ℝ) (x : B → ℝ) :
    chaos (wordTensor M d *ᵥ a) x = chaos a (Mᵀ *ᵥ x) := by
  have he : chaos (wordTensor M d *ᵥ a) x =
      ∑ w, a w * chaos (fun u => wordTensor M d u w) x := by
    unfold chaos
    simp only [Matrix.mulVec,dotProduct,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun u _ => ?_))
    ring
  rw [he]
  change _ = ∑ w, a w * raw (multiplicity w) (Mᵀ *ᵥ x)
  exact Finset.sum_congr rfl (fun w _ => congrArg (a w * ·) (chaos_wordTensor_column M hM w x))

#print axioms chaos_wordTensor_mulVec
end Green17.SymmetricChaos
