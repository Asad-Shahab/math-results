module
public import Green17.RoleTensorFlatten
public import Green17.SymmetrizeBlockProduct

public section
open Matrix
open scoped BigOperators
namespace Green17.SymmetricChaos

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem wordTensor_appendWord (M : Matrix B A ℝ) {p q : ℕ}
    (u : Fin p → B) (v : Fin q → B) (a : Fin p → A) (b : Fin q → A) :
    wordTensor M (p+q) (appendWord u v) (appendWord a b) =
      wordTensor M p u a * wordTensor M q v b := by
  simp [wordTensor, Fin.prod_univ_add, appendWord, ← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_right]

theorem wordTensor_mulVec_appendTensor (M : Matrix B A ℝ) {p q : ℕ}
    (a : (Fin p → A) → ℝ) (b : (Fin q → A) → ℝ) :
    wordTensor M (p+q) *ᵥ appendTensor a b =
      appendTensor (wordTensor M p *ᵥ a)
        (wordTensor M q *ᵥ b) := by
  funext w
  obtain ⟨⟨u,v⟩,rfl⟩ := appendWordEquiv.surjective w
  change (wordTensor M (p+q) *ᵥ appendTensor a b) (appendWord u v) =
    appendTensor (wordTensor M p *ᵥ a) (wordTensor M q *ᵥ b) (appendWord u v)
  rw [appendTensor_appendWord]
  simp only [Matrix.mulVec,dotProduct]
  rw [Finset.sum_mul_sum]
  rw [← Fintype.sum_prod_type (fun z : (Fin p → A) × (Fin q → A) =>
    wordTensor M p u z.1 * a z.1 * (wordTensor M q v z.2 * b z.2))]
  apply Fintype.sum_equiv (appendWordEquiv (ι := A) (d := p) (e := q)).symm
  intro z
  obtain ⟨⟨x,y⟩,rfl⟩ := (appendWordEquiv (ι := A) (d := p) (e := q)).surjective z
  rw [Equiv.symm_apply_apply]
  change wordTensor M (p+q) (appendWord u v) (appendWord x y) *
      appendTensor a b (appendWord x y) = _
  rw [wordTensor_appendWord,appendTensor_appendWord]
  ring

#print axioms wordTensor_mulVec_appendTensor
end Green17.SymmetricChaos
