import FrameTransport
import CoreShape
namespace StoneFive.Pivots
open scoped Matrix BigOperators

def altWeight (j : Fin 4) : ℝ := ![1,-1,1,-1] j

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
set_option synthInstance.maxSize 4096 in
private theorem four_masks :
  ∀ p : Equiv.Perm (Fin 4), (∀ i, p i≠i ∧ p (p i)≠i) →
    Equiv.Perm.sign p.symm = -1 ∧
    ∀ s : Fin 4 → Bool, (∃ i,s i=true) → (0<∏ j,maskSign (s j)) →
    (∃ i, s i=true ∧ (∀ j, p j=i → s j=true) ∧ (∀ j, j≠i → p j≠i → s j=false)) ∨
    ∃ t : Equiv.Perm (Fin 4), (∀ i,p (t i)=t (i+1)) ∧
      ((∀ i,s (t i)=true) ∨ (∀ i,s (t i)=![true,false,true,false] i)) := by decide

/-- Cycle order, including its starting label, and positive normalization are obtained
from the arbitrary ambient matrix. -/
theorem four_normal_form (A : M) (C : Mask) (size : C.card=4) (neg : minor A C<0)
    (zero : ∀ T : Mask,T.Nonempty → T ⊂ C → minor A T=0) (he : E0f A) (hq : Q0 A) :
    ∃ (B : M) (b : Fin 4→ℝ), E0f B ∧ Q0 B ∧ ((∀ i,b i=1) ∨ b=altWeight) ∧
      ∀ i j : Fin 4, B i.castSucc j.castSucc=if j=i+1 then b i else 0 := by
  classical
  let e : Fin 4≃C := (C.orderIsoOfFin size).toEquiv
  let L := labelled A C e
  have hd : L.det<0 := (det_labelled A C e).trans_lt neg
  have small {n : ℕ} (f : Fin n→Fin 4) (hp : 0<n) (hlt : n<4) :
      (L.submatrix f f).det=0 :=
    local_det_zero A C zero (fun i => (e (f i)).val) (fun _ => (e _).property) hp (by omega)
  have single (i : Fin 4) : L i i=0 := by
    have h := small (fun _ : Fin 1 => i) (by decide) (by decide)
    rw [Matrix.det_unique] at h; exact h
  have pair (i j : Fin 4) : StoneFive.pairMinor L i j=0 := by
    have h := small ![i,j] (by decide) (by decide)
    rw [Matrix.det_fin_two] at h
    simpa [StoneFive.pairMinor,Matrix.det_fin_two,Matrix.submatrix_apply] using h
  have tri (i j k : Fin 4) : StoneFive.tripleMinor L i j k=0 := by
    have h := small ![i,j,k] (by decide) (by decide)
    rw [Matrix.det_fin_three] at h
    simpa [StoneFive.tripleMinor,Matrix.det_fin_three,Matrix.submatrix_apply] using h
  obtain ⟨r,rnf,rgraph⟩ := StoneFive.core_is_cycle L hd.ne single pair tri
  let p := r.symm
  have edges (i j : Fin 4) : L i j≠0 ↔ j=p i := by
    rw [rgraph]; change i=r j ↔ j=r.symm i
    constructor
    · intro h; simp [h]
    · intro h; simp [h]
  have nf (i : Fin 4) : p i≠i ∧ p (p i)≠i := by
    constructor
    · intro g; have gg := congrArg r g; exact (rnf i).1 (by simpa [p] using gg.symm)
    · intro g; have gg := congrArg (fun x => r (r x)) g
      exact (rnf i).2.1 (by simpa [p] using gg.symm)
  obtain ⟨sgn,check⟩ := four_masks p nf
  have md := monomial_det L p edges
  rw [sgn] at md
  let w : Fin 4→ℝ := fun i => L i (p i)
  let s : Fin 4→Bool := fun i => decide (0<w i)
  have nz (i : Fin 4) : w i≠0 := (edges _ _).2 rfl
  have maskprod : 0 < ∏ j,maskSign (s j) := by
    have pp : 0 < ∏ j,w j := by
      change 0 < ∏ j,L j (p j)
      simp at md; linarith
    have heq (j : Fin 4) : ((maskSign (s j) : ℤ):ℝ)*|w j|=w j := by
      by_cases h : 0<w j
      · simp [maskSign,s,h,abs_of_pos h]
      · simp [maskSign,s,h,abs_of_nonpos (le_of_not_gt h)]
    by_contra! h
    have h' : (∏ j,((maskSign (s j):ℤ):ℝ))≤0 := by exact_mod_cast h
    have hh := mul_nonpos_of_nonpos_of_nonneg h' (Finset.prod_nonneg (s:=Finset.univ) (fun j _ => abs_nonneg (w j)))
    rw [← Finset.prod_mul_distrib] at hh; simp only [heq] at hh
    exact (not_lt_of_ge hh) pp
  obtain ⟨j,hj⟩ := positive_on_core A C e p edges (by decide) (he _ _ (empty_pivot A))
  rcases check s ⟨j,by simpa [s,w] using hj⟩ maskprod with ⟨i,yes,pr,rest⟩ | ⟨t,path,word⟩
  · exact (adjacent_labelled A C e p edges neg.ne he i (nf i).1 (of_decide_eq_true yes)
      (fun k g => of_decide_eq_true (pr k g))
      (fun k g f => lt_of_le_of_ne (le_of_not_gt (of_decide_eq_false (rest k g f))) (nz k)) hq).elim
  · obtain ⟨E,hE⟩ := Equiv.Perm.exists_extending_pair (fun i : Fin 4 => i.castSucc)
      (fun i => (e (t i)).val) (Fin.castSucc_injective 4) (Subtype.val_injective.comp (e.injective.comp t.injective))
    let l : V := Fin.snoc (fun i : Fin 4 => |w (t i)|⁻¹) 1
    have ls (i : Fin 4) : l i.castSucc=|w (t i)|⁻¹ := Fin.snoc_castSucc _ _ _
    have lp (i : I) : 0<l i := by
      refine Fin.lastCases ?_ (fun k => ?_) i
      · change 0 < l (Fin.last 4)
        dsimp only [l]; rw [Fin.snoc_last]; norm_num
      · rw [ls]; exact inv_pos.mpr (abs_pos.mpr (nz _))
    let b : Fin 4→ℝ := fun i => |w (t i)|⁻¹*w (t i)
    have bs (i : Fin 4) : b i = if s (t i) then 1 else -1 := by
      by_cases h : 0<w (t i)
      · simp [b,s,h,abs_of_pos h,(nz _)]
      · simp [b,s,h,abs_of_nonpos (le_of_not_gt h),nz]
    refine ⟨normalized A E l,b,E0f_normalized A E l lp he,Q0_normalized A E l lp hq,?_,?_⟩
    · rcases word with allp|alt
      · exact Or.inl (fun i => by rw [bs,allp]; rfl)
      · right; funext i; rw [bs,alt]; fin_cases i <;> rfl
    · intro i j
      simp only [normalized,ls,hE]
      by_cases eqn : j=i+1
      · subst j; rw [←path]; simp [b,w,L,labelled]
      · have h : L (t i) (t j)=0 := by
          by_contra nn; exact eqn (t.injective ((edges _ _).1 nn |>.trans (path i)))
        change |w (t i)|⁻¹ * L (t i) (t j) = _
        simp [h,eqn]

#print axioms four_normal_form
end StoneFive.Pivots
