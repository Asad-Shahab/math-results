module
public import Green17.MultiblockSplitBounds
public import Green17.SymmetricGradeUltra
public import Mathlib.Algebra.BigOperators.Fin

/-! Finite role maps act across tensor slots. Their operator bounds are
uniform in the number of physical coordinates. -/
public section
open Matrix WithLp
open scoped BigOperators Matrix.Norms.L2Operator
namespace Green17.SymmetricChaos
open Green17.Flattening

variable {A B : Type*}

@[expose] def wordTensor (M : Matrix B A ℝ) (d : ℕ) :
    Matrix (Fin d → B) (Fin d → A) ℝ :=
  fun u v => ∏ j, M (u j) (v j)

@[simp] theorem wordTensor_transpose (M : Matrix B A ℝ) (d : ℕ) :
    (wordTensor M d).transpose = wordTensor M.transpose d := rfl

theorem wordTensor_perm (M : Matrix B A ℝ) {d : ℕ}
    (u : Fin d → B) (v : Fin d → A) (τ : Equiv.Perm (Fin d)) :
    wordTensor M d (u ∘ τ) (v ∘ τ) = wordTensor M d u v := by
  unfold wordTensor
  exact Fintype.prod_equiv τ (fun j => M ((u ∘ τ) j) ((v ∘ τ) j))
    (fun j => M (u j) (v j)) (fun _ => rfl)

theorem wordTensor_append (M : Matrix B A ℝ) (p q : ℕ)
    (u : (Fin p → B) × (Fin q → B)) (v : (Fin p → A) × (Fin q → A)) :
    wordTensor M (p+q) (appendWordEquiv u) (appendWordEquiv v) =
      wordTensor M p u.1 v.1 * wordTensor M q u.2 v.2 := by
  unfold wordTensor
  rw [Fin.prod_univ_add]
  simp [appendWordEquiv,appendWord,← finSumFinEquiv_apply_left,← finSumFinEquiv_apply_right]

theorem wordTensor_block (M : Matrix B A ℝ) (p q : ℕ) :
    wordTensor M (p+q) =
      reindexMatrix appendWordEquiv.symm appendWordEquiv.symm
        (kroneckerReal (wordTensor M p) (wordTensor M q)) := by
  ext u v
  obtain ⟨u,rfl⟩ := appendWordEquiv.surjective u
  obtain ⟨v,rfl⟩ := appendWordEquiv.surjective v
  simpa [reindexMatrix,kroneckerReal] using wordTensor_append M p q u v

variable [Fintype A] [Fintype B] [DecidableEq A]

theorem wordTensor_symmetry (M : Matrix B A ℝ) {d : ℕ}
    {a : (Fin d → A) → ℝ} (ha : Symmetric a) : Symmetric (wordTensor M d *ᵥ a) := by
  intro u τ
  simp only [Matrix.mulVec,dotProduct]
  apply (Fintype.sum_equiv (wordPerm τ).symm _ _ ?_)
  intro w
  let v := (wordPerm τ).symm w
  have hv : v ∘ τ = w := (wordPerm τ).apply_symm_apply w
  rw [show w = v ∘ τ from hv.symm,wordTensor_perm,ha]
  simp only [show v ∘ τ = wordPerm τ v from rfl, Equiv.symm_apply_apply]

theorem opNorm_wordTensor_le (M : Matrix B A ℝ) (d : ℕ) :
    ‖wordTensor M d‖ ≤ ‖M‖^d := by
  induction d with
  | zero =>
    rw [pow_zero]
    apply opNorm_le_of_sq_bound _ zero_le_one
    let : Unique (Fin 0 → A) := Pi.uniqueOfIsEmpty (fun _ : Fin 0 => A)
    let : Unique (Fin 0 → B) := Pi.uniqueOfIsEmpty (fun _ : Fin 0 => B)
    intro x
    simp [wordTensor,Matrix.mulVec,dotProduct,Fintype.sum_unique]
  | succ d ih =>
    rw [wordTensor_block,pow_succ]
    have h1 : ‖wordTensor M 1‖ = ‖M‖ := by
      let a : (Fin 1 → B) ≃ B := Equiv.funUnique (Fin 1) B
      let b : (Fin 1 → A) ≃ A := Equiv.funUnique (Fin 1) A
      have h : wordTensor M 1 = reindexMatrix a b M := by
        ext x y
        simp [wordTensor,reindexMatrix,a,b,Fin.prod_univ_one]
      rw [h,opNorm_reindex]
    exact (opNorm_reindex_le _ _ _).trans <|
      (opNorm_kroneckerReal_le _ _).trans (by rw [h1]; gcongr)

#print axioms opNorm_wordTensor_le
#print axioms wordTensor_symmetry
end Green17.SymmetricChaos
