import ThreeCore
import Mathlib.Logic.Equiv.Fintype
namespace StoneFive.Pivots
open scoped Matrix BigOperators symmDiff

theorem minor_normalized (A : M) (e : I≃I) (l : V) (S : Mask) :
    minor (normalized A e l) S = (∏ i ∈ S, l i)*minor A (S.map e.toEmbedding) := by
  classical
  let T := S.map e.toEmbedding
  let g (i : S) : T := ⟨e i.val, Finset.mem_map.mpr ⟨i.val,i.property,rfl⟩⟩
  have bij : Function.Bijective g := by
    constructor
    · intro i j h; exact Subtype.ext (e.injective (congrArg Subtype.val h))
    · intro j; obtain ⟨i,hi,eqn⟩ := Finset.mem_map.mp j.property
      exact ⟨⟨i,hi⟩,Subtype.ext eqn⟩
  let E := Equiv.ofBijective g bij
  let _ : Fintype {i:I // i∈S} := Subtype.fintype (fun i:I => i∈S)
  let _ : Fintype {i:I // i∈T} := Subtype.fintype (fun i:I => i∈T)
  let B := A.toSquareBlockProp (fun i => i∈T)
  have eqn : (normalized A e l).toSquareBlockProp (fun i => i∈S) =
      Matrix.diagonal (fun i : S => l i.val) * B.submatrix E E := by
    ext i j; simp [Matrix.diagonal_mul,normalized,B,E,g,Matrix.toSquareBlockProp,Matrix.toBlock]
  have d := Matrix.det_submatrix_equiv_self E B
  change ((normalized A e l).toSquareBlockProp (fun i => i∈S)).det = _ * B.det
  rw [eqn,Matrix.det_mul,Matrix.det_diagonal,d]
  congr 1
  have hu : (@Finset.univ S (Subtype.fintype (fun i:I => i∈S))) = @Finset.univ S (Finset.Subtype.fintype S) := by ext; simp
  rw [hu]; exact Finset.prod_coe_sort S l

private theorem normalized_action (A : M) (e : I≃I) (l z : V) (i : I) :
    (normalized A e l *ᵥ z) i = l i * (A *ᵥ (z ∘ e.symm)) (e i) := by
  simp only [Matrix.mulVec,dotProduct,normalized,Function.comp_apply,Finset.mul_sum]
  apply Fintype.sum_equiv e; intro j; simp [mul_assoc]

/-- Simultaneous relabelling and positive row scaling preserve full semimonotonicity,
including singular matrices and pivots on arbitrary subsets. -/
theorem E0f_normalized (A : M) (e : I≃I) (l : V) (pos : ∀j,0<l j) (he : E0f A) :
    E0f (normalized A e l) := by
  intro S D pd z zn nz
  let T := S.map e.toEmbedding
  have valid : minor A T≠0 := by
    intro h
    have n := pivot_valid pd
    rw [minor_normalized] at n
    exact n (by change _ * minor A T=0; rw [h,mul_zero])
  let P := ppt A T
  have pp : IsPivot A T P := ppt_spec _ _ valid
  let y := D *ᵥ z
  let x := mix S z y
  let w := mix S y z
  have orig : w = normalized A e l *ᵥ x := (pivot_symm pd z y).mp rfl
  let oldx := x ∘ e.symm
  let oldw : V := fun j => w (e.symm j) / l (e.symm j)
  have rel : oldw=A *ᵥ oldx := by
    funext j; dsimp [oldw,oldx]
    rw [orig,normalized_action,Equiv.apply_symm_apply]
    exact mul_div_cancel_left₀ _ (pos _).ne'
  let u := mix T oldx oldw
  let v := mix T oldw oldx
  have rel' : v=P *ᵥ u := (pp oldx oldw).mp rel
  have mem (j : I) : e j∈T ↔ j∈S := by simp [T]
  have uf (j : I) : u (e j) = if j∈S then z j/l j else z j := by
    by_cases hj : j∈S <;> simp [u,mix,oldx,oldw,x,w,mem,hj]
  have vf (j : I) : v (e j) = if j∈S then y j else y j/l j := by
    by_cases hj : j∈S <;> simp [v,mix,oldx,oldw,x,w,mem,hj]
  have un : NN u := by
    intro j; obtain ⟨i,rfl⟩ := e.surjective j
    rw [uf]; split
    · exact div_nonneg (zn i) (pos i).le
    · exact zn i
  have une : u≠0 := by
    intro zero; apply nz; funext i
    have h := congrFun zero (e i)
    rw [uf] at h
    by_cases m : i∈S <;> simpa [m,(pos i).ne'] using h
  obtain ⟨j,hj,hv⟩ := he _ _ pp u un une
  obtain ⟨i,rfl⟩ := e.surjective j
  rw [←rel',vf] at hv
  rw [uf] at hj
  refine ⟨i,?_,?_⟩
  · by_cases m : i∈S
    · rw [ite_eq_left m] at hj; by_contra! h; exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg h (pos i).le)) hj
    · simpa [m] using hj
  · by_cases m : i∈S
    · simpa [m,y] using hv
    · rw [ite_eq_right m] at hv; by_contra! h; exact (not_lt_of_ge hv) (div_neg_of_neg_of_pos h (pos i))

#print axioms E0f_normalized
end StoneFive.Pivots

