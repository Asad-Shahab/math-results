import LabelledCore
import Mathlib.Data.Finset.Sort
namespace StoneFive.Pivots
open scoped Matrix BigOperators symmDiff

theorem permutation_term {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (hd : L.det ≠ 0) :
    ∃ p : Equiv.Perm (Fin n), ∀ i, L i (p i) ≠ 0 := by
  classical
  by_contra! hn
  apply hd
  rw [Matrix.det_apply']; apply Finset.sum_eq_zero
  intro r _
  obtain ⟨i,hi⟩ := hn r.symm
  have hz : ∏ j, L (r j) j = 0 := Finset.prod_eq_zero (Finset.mem_univ (r.symm i)) (by simpa using hi)
  simp [hz]

theorem monomial_det {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (p : Equiv.Perm (Fin n))
    (edges : ∀ i j,L i j≠0 ↔ j=p i) :
    L.det = (Equiv.Perm.sign p.symm : ℤ) * (∏ i,L i (p i)) := by
  let b := fun i => L i (p i)
  have form : L = (Matrix.diagonal b).submatrix id p.symm := by
    ext r j
    by_cases e : j=p r
    · subst j; simp [b]
    · have eqn : L r j=0 := by by_contra hn; exact e ((edges _ _).1 hn)
      have h : r ≠ p.symm j := by intro g; exact e (by rw [g]; simp)
      simp [Matrix.submatrix_apply,eqn,h]
  calc L.det = ((Matrix.diagonal b).submatrix id p.symm).det := congrArg Matrix.det form
    _ = _ := by rw [Matrix.det_permute',Matrix.det_diagonal]

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem three_masks :
  ∀ (p : Equiv.Perm (Fin 3)), (∀ i, p i≠i) →
    (Equiv.Perm.sign p.symm=1) ∧ (∀ i j, j=i ∨ j=p i ∨ p j=i) ∧
    ∀ s : Fin 3 → Bool, (∃ j,s j=true) → (∏ j,maskSign (s j))<0 →
      ∃ i, s i=true ∧ (∀ j, p j=i → s j=true) ∧ (∀ j, j≠i → p j≠i → s j=false) := by decide

theorem three_core_impossible (A : M) (C : Mask) (size : C.card=3) (neg : minor A C<0)
    (zero : ∀ T : Mask,T.Nonempty → T ⊂ C → minor A T=0) (he : E0f A) : ¬Q0 A := by
  let e : Fin 3≃C := (C.orderIsoOfFin size).toEquiv
  let L := labelled A C e
  have hd : L.det<0 := (det_labelled A C e).trans_lt neg
  have diag (i : Fin 3) : L i i=0 := by
    have h := local_det_zero A C zero (fun _ : Fin 1 => (e i).val) (fun _ => (e i).property)
      (by decide) (by omega)
    rw [Matrix.det_unique] at h; exact h
  have pair (i j : Fin 3) (nz : L i j≠0) : L j i=0 := by
    let f : Fin 2→I := ![(e i).val,(e j).val]
    have h := local_det_zero A C zero f (fun k => by fin_cases k <;> exact (e _).property)
      (by decide) (by omega)
    rw [Matrix.det_fin_two] at h
    change L i i * L j j - L i j * L j i = 0 at h
    simpa [diag,nz] using h
  obtain ⟨p,term⟩ := permutation_term L hd.ne
  have nf (i : Fin 3) : p i≠i := by intro g; exact term i (by rw [g,diag])
  obtain ⟨psign,poss,signs⟩ := three_masks p nf
  have edges (i j : Fin 3) : L i j≠0 ↔ j=p i := by
    constructor
    · intro nz; rcases poss i j with eqn|eqn|eqn
      · subst j; exact (nz (diag i)).elim
      · exact eqn
      · exact (nz (pair j i (by simpa [eqn] using term j))).elim
    · rintro rfl; exact term i
  have hprod := monomial_det L p edges
  rw [psign] at hprod
  have prod : (∏ j,L j (p j))<0 := by simpa [hprod] using hd
  obtain ⟨j,hj⟩ := positive_on_core A C e p edges (by decide) (he _ _ (empty_pivot A))
  obtain ⟨i,here,prev,other⟩ := signs (fun j => decide (0<L j (p j)))
    ⟨j,by simpa using hj⟩ (sign_product _ prod)
  apply adjacent_labelled A C e p edges neg.ne he i (nf i) (of_decide_eq_true here)
  · intro k eqn; exact of_decide_eq_true (prev k eqn)
  · intro k h1 h2
    have h := other k h1 h2
    exact lt_of_le_of_ne (le_of_not_gt (of_decide_eq_false h)) (term k)

theorem reduce_to_four (A : M) (he : E0f A) (hq : Q0 A) (hn : ¬P0 A) :
    ∃ (R : Mask) (B : M) (C : Mask), IsPivot A R B ∧ E0f B ∧ Q0 B ∧
      minor B C<0 ∧ C.card=4 ∧
      (∀ T : Mask, T.Nonempty → T ⊂ C → minor B T=0) ∧
      (∀ T : Mask, T.card<C.card → (C ∆ T).card<C.card → minor B T=0) := by
  obtain ⟨R,B,C,hp,be,bq,neg,size,proper,mixed⟩ := reduce_to_three_or_four A he hq hn
  rcases size with h|h
  · exact (three_core_impossible B C h neg proper be bq).elim
  · exact ⟨R,B,C,hp,be,bq,neg,h,proper,mixed⟩

/-- Every order-one through order-three principal minor is nonnegative. This
also applies after every valid pivot by the already proved class invariances. -/
theorem small_nonnegative (A : M) (he : E0f A) (hq : Q0 A) (S : Mask) (hs : S.card≤3) :
    0≤minor A S := by
  by_contra! ns
  have hn : ¬P0 A := fun h => (not_lt_of_ge (h S)) ns
  obtain ⟨R,B,C,hp,neg,least⟩ := least_negative_frame hn
  have pr := proper_core_minors_zero hp neg least
  have be := E0f_pivot hp he
  have bq := Q0_pivot hp hq
  have bound : C.card≤3 := by
    by_contra! g; exact (not_lt_of_ge (least _ _ (empty_pivot A) S (by omega))) ns
  have nz : C.card≠0 := by intro h; rw [Finset.card_eq_zero.mp h,minor_empty] at neg; norm_num at neg
  have one : C.card≠1 := by
    intro h; obtain ⟨i,eqn⟩ := Finset.card_eq_one.mp h
    rw [eqn,minor_single] at neg; exact (not_lt_of_ge (diag_nonneg (he _ _ hp) i)) neg
  have two : C.card≠2 := by
    intro h; obtain ⟨i,j,ne,eqn⟩ := Finset.card_eq_two.mp h; subst C
    have sub (k : I) (hk : k ∈ ({i,j}:Mask)) : ({k}:Mask) ⊂ {i,j} :=
      Finset.ssubset_iff_subset_ne.mpr ⟨by simpa using hk,fun eqn => by
        have g := congrArg Finset.card eqn; simp [ne] at g⟩
    have di := pr {i} (by simp) (sub i (by simp)); have dj := pr {j} (by simp) (sub j (by simp))
    rw [minor_single] at di dj; exact two_core_impossible B i j ne di dj neg be bq
  exact three_core_impossible B C (by omega) neg pr be bq

#print axioms reduce_to_four
#print axioms small_nonnegative
end StoneFive.Pivots

