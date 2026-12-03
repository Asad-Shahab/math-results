import FrameTransport
import Alternating
import CycleExtension
namespace StoneFive.Pivots
open scoped Matrix BigOperators symmDiff

def borderMat (b c d : Fin 4 → ℝ) (a : ℝ) : M :=
  !![0,b 0,0,0,c 0; 0,0,b 1,0,c 1; 0,0,0,b 2,c 2; b 3,0,0,0,c 3; d 0,d 1,d 2,d 3,a]

theorem border_representation (B : M) (b : Fin 4 → ℝ)
    (shape : ∀ i j : Fin 4,B i.castSucc j.castSucc=if j=i+1 then b i else 0) :
    B=borderMat b (fun i => B i.castSucc 4) (fun i => B 4 i.castSucc) (B 4 4) := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals first
    | rfl
    | exact shape 0 0
    | exact shape 0 1
    | exact shape 0 2
    | exact shape 0 3
    | exact shape 1 0
    | exact shape 1 1
    | exact shape 1 2
    | exact shape 1 3
    | exact shape 2 0
    | exact shape 2 1
    | exact shape 2 2
    | exact shape 2 3
    | exact shape 3 0
    | exact shape 3 1
    | exact shape 3 2
    | exact shape 3 3

def firstFour : Mask := {0,1,2,3}

/-- An opposite minor across a negative four-core is nonpositive whenever
its symmetric difference with the core has size at most three. -/
theorem opposite_four (A : M) (he : E0f A) (hq : Q0 A) (hn : minor A firstFour<0)
    (T : Mask) (hs : (firstFour ∆ T).card≤3) : minor A T≤0 := by
  let p := ppt_spec A firstFour hn.ne
  have nn := small_nonnegative _ (E0f_pivot p he) (Q0_pivot p hq) _ hs
  have g := pivot_minor p (firstFour ∆ T)
  have eqn : firstFour ∆ (firstFour ∆ T) = T := by ext; simp
  rw [eqn] at g
  rw [←g]; exact mul_nonpos_of_nonneg_of_nonpos nn hn.le

theorem border_core_det (b c d : Fin 4→ℝ) (a : ℝ) :
    minor (borderMat b c d a) firstFour = -(b 0 * b 1 * b 2 * b 3) := by
  have image4 : Finset.univ.image (Fin.castSucc : Fin 4→I) = firstFour := by decide
  rw [←image4,←det_list_on _ _ (Fin.castSucc_injective 4)]
  simp [Matrix.det_succ_row_zero,Fin.sum_univ_succ,Matrix.submatrix_apply,borderMat,
    show (1:Fin 4).succAbove 2 = 3 from rfl] <;> ring

private theorem pair_nn (A : M) (he : E0f A) (hq : Q0 A) (f : Fin 2→I) (hi : Function.Injective f) :
    0≤(A.submatrix f f).det := by
  rw [det_list_on _ _ hi]
  exact small_nonnegative _ he hq _ (by
    rw [Finset.card_image_of_injective _ hi]; decide)

private theorem triple_zero (A : M) (he : E0f A) (hq : Q0 A) (hn : minor A firstFour<0)
    (f : Fin 3→I) (hi : Function.Injective f) (hs : (firstFour ∆ Finset.univ.image f).card ≤ 3) :
    (A.submatrix f f).det=0 := by
  rw [det_list_on _ _ hi]; apply le_antisymm (opposite_four A he hq hn _ hs)
  exact small_nonnegative _ he hq _ (by rw [Finset.card_image_of_injective _ hi]; decide)

theorem border_triples (b c d : Fin 4→ℝ) (a : ℝ) (he : E0f (borderMat b c d a))
    (hq : Q0 (borderMat b c d a)) (neg : minor (borderMat b c d a) firstFour<0) (i : Fin 4) :
    b i * c (i+1) * d i = 0 := by
  let f : Fin 3→I := ![i.castSucc,(i+1).castSucc,4]
  have g := triple_zero _ he hq neg f (by fin_cases i <;> decide) (by fin_cases i <;> decide)
  rw [Matrix.det_fin_three] at g
  fin_cases i <;> simpa [f,borderMat,Matrix.submatrix_apply,mul_assoc,mul_comm,mul_left_comm] using g

private theorem bordered_alt_det (c d : StoneFive.V) (a : ℝ) :
    (StoneFive.mat c d a).det = -StoneFive.pivotA c d a := by
  simp [Matrix.det_succ_row_zero,Fin.sum_univ_succ,Matrix.submatrix_apply,StoneFive.mat,StoneFive.pivotA,
    show (1:Fin 4).succAbove 2 = 3 from rfl,
    show (2:Fin 4).succAbove 2 = 3 from rfl,
    show (3:Fin 4).succAbove 2 = 2 from rfl,
    show (1:Fin 5).succAbove 2 = 3 from rfl,
    show (1:Fin 5).succAbove 3 = 4 from rfl,
    show (2:Fin 5).succAbove 2 = 3 from rfl,
    show (2:Fin 5).succAbove 3 = 4 from rfl,
    show (3:Fin 5).succAbove 2 = 2 from rfl,
    show (3:Fin 5).succAbove 3 = 4 from rfl,
    show (4:Fin 5).succAbove 2 = 2 from rfl,
    show (4:Fin 5).succAbove 3 = 3 from rfl] <;> ring

theorem alternating_case (c d : StoneFive.V) (a : ℝ) (he : E0f (StoneFive.mat c d a))
    (hq : Q0 (StoneFive.mat c d a)) : False := by
  let b : Fin 4→ℝ := ![1,-1,1,-1]
  let u : Fin 4→ℝ := ![c.x,c.y,c.z,c.w]
  let v : Fin 4→ℝ := ![d.x,d.y,d.z,d.w]
  have form : StoneFive.mat c d a = borderMat b u v a := rfl
  have hn : minor (StoneFive.mat c d a) firstFour<0 := by
    rw [form,border_core_det]; norm_num [b]
  have hfull := opposite_four _ he hq hn Finset.univ (by decide)
  have detEq : minor (StoneFive.mat c d a) Finset.univ = (StoneFive.mat c d a).det := by
    have g := det_list_on (StoneFive.mat c d a) (id : I→I) Function.injective_id
    simpa using g.symm
  rw [detEq,bordered_alt_det] at hfull
  have t0 := border_triples b u v a he hq hn 3
  have t2 := border_triples b u v a he hq hn 1
  have p0 := pair_nn _ he hq ![0,4] (by decide)
  have p2 := pair_nn _ he hq ![2,4] (by decide)
  rw [Matrix.det_fin_two] at p0 p2
  simp [Matrix.submatrix_apply,StoneFive.mat] at p0 p2
  norm_num [b,u,v] at t0 t2
  obtain ⟨q,F,N⟩ := StoneFive.alternating_matrix_witness_of_border c d a
    (diag_nonneg (he _ _ (empty_pivot _)) 4) (by linarith)
    (by linarith) (by linarith) (mul_eq_zero.mpr t0) (mul_eq_zero.mpr t2)
  obtain ⟨z,hz,hw,hc⟩ := hq q F
  exact N ⟨z,⟨hz,hw⟩,hc⟩

#print axioms border_triples
#print axioms alternating_case
end StoneFive.Pivots
