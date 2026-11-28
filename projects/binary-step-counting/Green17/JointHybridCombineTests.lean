module
public import Green17.JointHybridPrefixGlobalWeak
public import Green17.PhaseHybridSelective

public section
open MeasureTheory
open scoped BigOperators
namespace Green17.PhaseHaar

variable {n : ℕ} {J : Type*} [Fintype J]

@[expose] def hybridTestRoleCoefficients (c : J → (Fin n → Fin 3) → ℝ)
    (role : J → Fin 3) (β : J → ℝ) (t : ℝ) (r : Fin 3) (w : Fin n → Fin 3) : ℝ :=
  ∑ j, if role j = r then (t * β j) * c j w else 0

theorem jointHybridPolynomial_combine (b : Fin n → Bool)
    (c : J → (Fin n → Fin 3) → ℝ) (role : J → Fin 3) (β : J → ℝ) (t : ℝ)
    (x : ∀ a, JointHybridBlock (b a)) :
    (∑ r, jointHybridPolynomial b r (hybridTestRoleCoefficients c role β t r) x) =
      t * ∑ j, β j * jointHybridPolynomial b (role j) (c j) x := by
  classical
  have he (r : Fin 3) :
      jointHybridPolynomial b r (hybridTestRoleCoefficients c role β t r) x =
        ∑ j, if role j = r then (t * β j) * jointHybridPolynomial b r (c j) x else 0 := by
    unfold jointHybridPolynomial hybridRowPolynomial hybridTestRoleCoefficients
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : role j = r
    · simp only [h, if_true, Finset.mul_sum, mul_assoc]
    · simp [h]
  simp_rw [he]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single (role j)]
  · simp [mul_assoc]
  · intro r _ hr
    simp [Ne.symm hr]
  · simp

theorem hybridTestRoleCoefficients_degree
    (c : J → (Fin n → Fin 3) → ℝ) (role : J → Fin 3)
    (β : J → ℝ) (t : ℝ) (D : ℕ) (hD : ∀ j w, D < varyingDegree w → c j w = 0)
    (r : Fin 3) (w : Fin n → Fin 3) (hw : D < varyingDegree w) :
    hybridTestRoleCoefficients c role β t r w = 0 := by
  unfold hybridTestRoleCoefficients
  apply Finset.sum_eq_zero
  intro j _
  simp [hD j w hw]

theorem hybridTestRoleCoefficients_influence
    (c : J → (Fin n → Fin 3) → ℝ) (role : J → Fin 3)
    (β : J → ℝ) (t : ℝ) (r : Fin 3) (i : Fin n) :
    modeInfluence (hybridTestRoleCoefficients c role β t r) i ≤
      (∑ j, (t * β j)^2) * ∑ j, modeInfluence (c j) i := by
  classical
  unfold modeInfluence
  rw [Finset.sum_comm (s := (Finset.univ : Finset J)),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w _
  by_cases hw : w i = 0
  · simp [hw]
  · simp only [hw,ite_false,hybridTestRoleCoefficients]
    let b (j : J) := if role j = r then t * β j else 0
    have he (j : J) : (if role j = r then t * β j * c j w else 0) = b j * c j w := by
      by_cases hj : role j = r <;> simp [hj,b]
    simp_rw [he]
    apply (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ b (fun j => c j w)).trans
    apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : role j = r
    · simp [b,hj]
    · simpa [b,hj] using (sq_nonneg (t * β j))

theorem hybridTestRoleCoefficients_energy
    (c : J → (Fin n → Fin 3) → ℝ) (role : J → Fin 3)
    (β : J → ℝ) (t : ℝ) (r : Fin 3) :
    (∑ w, (hybridTestRoleCoefficients c role β t r w)^2) ≤
      (∑ j, (t * β j)^2) * ∑ j, ∑ w, (c j w)^2 := by
  classical
  rw [Finset.sum_comm (s := (Finset.univ : Finset J)),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w _
  unfold hybridTestRoleCoefficients
  let b (j : J) := if role j = r then t * β j else 0
  have he (j : J) : (if role j = r then t * β j * c j w else 0) = b j * c j w := by
    by_cases hj : role j = r <;> simp [hj,b]
  simp_rw [he]
  apply (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ b (fun j => c j w)).trans
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : role j = r
  · simp [b,hj]
  · simpa [b,hj] using (sq_nonneg (t * β j))

#print axioms hybridTestRoleCoefficients_energy
#print axioms hybridTestRoleCoefficients_influence
#print axioms jointHybridPolynomial_combine
#print axioms hybridTestRoleCoefficients_degree
end Green17.PhaseHaar
