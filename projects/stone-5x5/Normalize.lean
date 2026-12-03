import Reduction
import Mathlib.Tactic.Ring
namespace StoneFive.Pivots
open scoped Matrix

/-- B is obtained by simultaneous reindexing and positive row scaling, stated in
matrix entries. Normalizing a cyclic core uses exactly this operation. -/
def normalized (A : M) (e : I ≃ I) (l : V) : M :=
  fun i j => l i * A (e i) (e j)

private theorem action (A : M) (e : I≃I) (l z : V) (i : I) :
    (normalized A e l *ᵥ z) i = l i * (A *ᵥ (z ∘ e.symm)) (e i) := by
  simp only [Matrix.mulVec,dotProduct,normalized,Function.comp_apply,Finset.mul_sum]
  apply Fintype.sum_equiv e
  intro j; simp [mul_assoc]

theorem Q0_normalized (A : M) (e : I≃I) (l : V) (pos : ∀ i, 0<l i)
    (H : Q0 A) : Q0 (normalized A e l) := by
  intro q hf
  let r : V := fun j => q (e.symm j) / l (e.symm j)
  have ident (v : V) (i : I) :
      ((normalized A e l *ᵥ v) + q) i = l i * ((A *ᵥ (v ∘ e.symm))+r) (e i) := by
    simp only [Pi.add_apply,action,r,Equiv.symm_apply_apply,mul_add]
    rw [mul_div_cancel₀ _ (pos i).ne']
  obtain ⟨v,hv,hw⟩ := hf
  have fnn : NN (A *ᵥ (v ∘ e.symm)+r) := by
    intro j
    have h := hw (e.symm j)
    rw [ident,Equiv.apply_symm_apply] at h
    exact nonneg_of_mul_nonneg_right h (pos _)
  obtain ⟨x,hx,hy,hc⟩ := H r ⟨v ∘ e.symm,fun j => hv _,fnn⟩
  have comp_eq : ((x ∘ e) ∘ e.symm) = x := by funext j; simp
  refine ⟨x ∘ e,fun j => hx _,?_,?_⟩
  · intro j; rw [ident,comp_eq]; exact mul_nonneg (pos j).le (hy _)
  · intro j; rw [ident,comp_eq]
    change x (e j) * (l j * _) = 0
    rw [mul_left_comm,hc, mul_zero]

theorem E0_normalized (A : M) (e : I≃I) (l : V) (pos : ∀ i, 0<l i)
    (H : E0 A) : E0 (normalized A e l) := by
  intro v hv hne
  have nn : NN (v ∘ e.symm) := fun j => hv _
  have ne : v ∘ e.symm ≠ 0 := by
    intro eqn; apply hne; funext j
    simpa using congrFun eqn (e j)
  obtain ⟨j,hj,hA⟩ := H _ nn ne
  refine ⟨e.symm j,hj,?_⟩
  rw [action,Equiv.apply_symm_apply]
  exact mul_nonneg (pos _).le hA

#print axioms Q0_normalized
#print axioms E0_normalized
end StoneFive.Pivots

