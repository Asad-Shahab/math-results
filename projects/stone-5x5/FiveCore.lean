import Pivots
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace StoneFive.Pivots
open scoped Matrix BigOperators

theorem det_list_zero (A : M)
    (h : ∀ S : Mask, S.Nonempty → S.card < 5 → minor A S = 0)
    {k : ℕ} (hk : 0 < k) (hlt : k < 5) (f : Fin k → I) : (A.submatrix f f).det = 0 := by
  classical
  by_cases inj : Function.Injective f
  · let e : Fin k ↪ I := ⟨f,inj⟩
    let S : Mask := Finset.univ.map e
    have mem (i : Fin k) : f i ∈ S := Finset.mem_map.mpr ⟨i,Finset.mem_univ i,rfl⟩
    let g : Fin k → {j : I // j ∈ S} := fun i => ⟨f i,mem i⟩
    have bij : Function.Bijective g := by
      constructor
      · intro i j eqn; exact inj (congrArg Subtype.val eqn)
      · intro j; obtain ⟨i,_,hi⟩ := Finset.mem_map.mp j.2
        exact ⟨i,Subtype.ext hi⟩
    let E := Equiv.ofBijective g bij
    let _ : Fintype {i : I // i ∈ S} := Subtype.fintype (fun i : I => i ∈ S)
    have d := Matrix.det_submatrix_equiv_self E (A.toSquareBlockProp (fun i => i ∈ S))
    have z : minor A S = 0 := h S ⟨_,mem ⟨0,hk⟩⟩ (by simpa [S] using hlt)
    exact d.trans z
  · unfold Function.Injective at inj; push Not at inj
    obtain ⟨i,j,eqn,ne⟩ := inj
    apply Matrix.det_zero_of_row_eq ne
    funext l
    simp [Matrix.submatrix_apply,eqn]

def ShortFree (A : M) : Prop :=
  (∀ i, A i i = 0) ∧
  (∀ i j, A i j ≠ 0 → A j i = 0) ∧
  (∀ i j k, A i j ≠ 0 → A j k ≠ 0 → A k i = 0) ∧
  (∀ i j k l, A i j ≠ 0 → A j k ≠ 0 → A k l ≠ 0 → A l i = 0)

theorem short_free (A : M) (h : ∀ S : Mask, S.Nonempty → S.card<5 → minor A S=0) :
    ShortFree A := by
  have single (i : I) : A i i=0 := by
    have H := det_list_zero A h (k:=1) (by decide) (by decide) ![i]
    rw [Matrix.det_unique] at H
    exact H
  have pair (i j : I) (a : A i j ≠ 0) : A j i=0 := by
    have H := det_list_zero A h (k:=2) (by decide) (by decide) ![i,j]
    rw [Matrix.det_fin_two] at H
    simpa [Matrix.submatrix_apply,single,a] using H
  have tri (i j k : I) (a : A i j ≠ 0) (b : A j k ≠ 0) : A k i=0 := by
    have H := det_list_zero A h (k:=3) (by decide) (by decide) ![i,j,k]
    rw [Matrix.det_fin_three] at H
    simpa [Matrix.submatrix_apply,single,pair i j a,pair j k b,a,b] using H
  refine ⟨single,pair,tri,?_⟩
  intro i j k l a b c
  by_contra d
  have H := det_list_zero A h (k:=4) (by decide) (by decide) ![i,j,k,l]
  have form : A.submatrix ![i,j,k,l] ![i,j,k,l] =
      !![0,A i j,0,0; 0,0,A j k,0; 0,0,0,A k l; A l i,0,0,0] := by
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [Matrix.submatrix_apply,single,pair i j a,pair j k b,pair k l c,pair l i d,
        tri i j k a b,tri j k l b c,tri k l i c d,tri l i j d a]
  rw [form] at H
  simp [Matrix.det_succ_row_zero,Fin.sum_univ_succ,Matrix.submatrix_apply,a,b,c,d,
    show (1:Fin 4).succAbove 2 = 3 from rfl] at H

def Long (p : Equiv.Perm I) := ∀ i, p i ≠ i ∧ p (p i) ≠ i ∧
  p (p (p i)) ≠ i ∧ p (p (p (p i))) ≠ i

private theorem all_five (p : Equiv.Perm I) (hp : Long p) (i j : I) :
    j=i ∨ j=p i ∨ j=p (p i) ∨ j=p (p (p i)) ∨ j=p (p (p (p i))) := by
  have h := hp i
  have h1 := hp (p i)
  have h2 := hp (p (p i))
  have h3 := hp (p (p (p i)))
  by_contra! hn
  have Z : (Finset.univ : Finset I).card ≥ 6 := by
    have eqn : ({i,p i,p (p i),p (p (p i)),p (p (p (p i))),j} : Finset I).card=6 := by
      simp [h.1.symm,h.2.1.symm,h.2.2.1.symm,h.2.2.2.symm,h1.1.symm,h1.2.1.symm,
        h1.2.2.1.symm,h2.1.symm,h2.2.1.symm,h3.1.symm,hn.1.symm,hn.2.1.symm,
        hn.2.2.1.symm,hn.2.2.2.1.symm,hn.2.2.2.2.symm]
    rw [←eqn]
    apply Finset.card_le_card (Finset.subset_univ _)
  simp at Z

private theorem p5 (p : Equiv.Perm I) (h : Long p) (i : I) : p (p (p (p (p i)))) = i := by
  rcases all_five p h i (p (p (p (p (p i))))) with e|e|e|e|e
  · exact e
  · exact ((h i).2.2.2 (p.injective e)).elim
  · exact ((h i).2.2.1 (p.injective (p.injective e))).elim
  · exact ((h i).2.1 (p.injective (p.injective (p.injective e)))).elim
  · exact ((h i).1 (p.injective (p.injective (p.injective (p.injective e))))).elim

theorem five_shape (A : M) (hd : A.det ≠ 0) (sf : ShortFree A) :
    ∃ p : Equiv.Perm I, Long p ∧ ∀ i j, A i j ≠ 0 ↔ j = p i := by
  classical
  have ex : ∃ p : Equiv.Perm I, ∀ j, A (p j) j ≠ 0 := by
    by_contra! hn
    apply hd
    rw [Matrix.det_apply']; apply Finset.sum_eq_zero
    intro p _; obtain ⟨j,hj⟩ := hn p
    have hz : ∏ j, A (p j) j=0 := Finset.prod_eq_zero (Finset.mem_univ j) hj
    simp [hz]
  obtain ⟨r,hr⟩ := ex
  let p := r.symm
  have e (i : I) : A i (p i) ≠ 0 := by simpa [p] using hr (r.symm i)
  obtain ⟨one,two,three,four⟩ := sf
  have lo : Long p := by
    intro i; refine ⟨?_,?_,?_,?_⟩
    · intro h; exact e i (by rw [h,one])
    · intro h; exact e (p i) (by rw [h]; exact two _ _ (e i))
    · intro h; exact e (p (p i)) (by rw [h]; exact three _ _ _ (e i) (e _))
    · intro h; exact e (p (p (p i))) (by rw [h]; exact four _ _ _ _ (e i) (e _) (e _))
  refine ⟨p,lo,?_⟩
  intro i j; constructor
  · intro hij
    rcases all_five p lo j i with f|f|f|f|f
    · subst i; exact (hij (one _)).elim
    · subst i; exact (hij (two _ _ (e j))).elim
    · subst i; exact (hij (three _ _ _ (e j) (e _))).elim
    · subst i; exact (hij (four _ _ _ _ (e j) (e _) (e _))).elim
    · rw [f]; exact (p5 p lo j).symm
  · rintro rfl; exact e i

private theorem sign_long (p : Equiv.Perm I) (lo : Long p) : Equiv.Perm.sign p = 1 := by
  have hp : p ^ 5 = 1 := by
    apply Equiv.Perm.ext; intro i
    simpa [pow_succ,Equiv.Perm.mul_apply] using p5 p lo i
  have hs := congrArg Equiv.Perm.sign hp
  rw [map_pow,map_one] at hs
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h|h
  · exact h
  · rw [h] at hs; exact ((by decide : (-1 : ℤˣ)^5 ≠ 1) hs).elim

theorem full_cycle_not_Q0 (A : M) (hd : A.det<0) (he : E0 A)
    (p : Equiv.Perm I) (lo : Long p) (edge : ∀ i j, A i j ≠ 0 ↔ j=p i) : ¬ Q0 A := by
  classical
  let b := fun i => A i (p i)
  have bn (i : I) : b i ≠ 0 := (edge i _).2 rfl
  have mv (v : V) (i : I) : (A *ᵥ v) i = b i * v (p i) := by
    change ∑ j, A i j * v j = _
    apply Finset.sum_eq_single (p i)
    · intro j _ hj; have hz : A i j = 0 := by by_contra h; exact hj ((edge i j).1 h)
      simp [hz]
    · simp
  obtain ⟨i,_,hbi⟩ := he (1:V) (fun _ => zero_le_one) (by intro h; have e := congrFun h 0; norm_num at e)
  rw [mv] at hbi
  have bpos : 0 < b i := lt_of_le_of_ne (by simpa using hbi) (Ne.symm (bn i))
  let q : V := fun j => if j=i then -b i else 1
  let f : V := fun j => if j=p i then 1 else 0
  intro HQ
  obtain ⟨z,hz,hw,hc⟩ := HQ q (by
    refine ⟨f,?_,?_⟩
    · intro j; simp [f]; split <;> norm_num
    · intro j; simp only [Pi.add_apply,mv]
      by_cases h : j=i
      · subst j; simp [f,q]
      · simp [f,q,h])
  have start : 0 < z (p i) := by
    by_contra! n
    have e := le_antisymm n (hz _)
    have w := hw i; simp [Pi.add_apply,mv,q,e] at w
    linarith
  have step (j : I) (zj : 0 < z j) : 0 < z (p j) := by
    by_cases h : j=i
    · simpa [h] using start
    · have w := (mul_eq_zero.mp (hc j)).resolve_left zj.ne'
      by_contra! n
      have e := le_antisymm n (hz _)
      simp [Pi.add_apply,mv,q,h,e] at w
  have allpos (j : I) : 0 < z j := by
    rcases all_five p lo (p i) j with e|e|e|e|e <;> rw [e]
    · exact start
    · exact step _ start
    · exact step _ (step _ start)
    · exact step _ (step _ (step _ start))
    · exact step _ (step _ (step _ (step _ start)))
  have bneg (j : I) (h : j ≠ i) : b j < 0 := by
    have w := (mul_eq_zero.mp (hc j)).resolve_left (allpos j).ne'
    simp only [Pi.add_apply,mv,q,ite_eq_right h] at w
    by_contra! n
    linarith [mul_nonneg n (hz (p j))]
  have signProd : 0 < ∏ j : I, (if j=i then b j else -b j) := by
    apply Finset.prod_pos; intro j _
    split
    · next eqn => simpa [eqn] using bpos
    · next ne => exact neg_pos.mpr (bneg j ne)
  have peq : (∏ j : I, if j=i then b j else -b j) = ∏ j : I, b j := by
    fin_cases i <;> simp [Fin.prod_univ_succ]
  have form : A = (Matrix.diagonal b).submatrix id p.symm := by
    ext r j
    by_cases e : j=p r
    · subst j; simp [b]
    · have eqn : A r j=0 := by by_contra hn; exact e ((edge _ _).1 hn)
      have n : r ≠ p.symm j := by intro g; exact e (by rw [g]; simp)
      simp [Matrix.submatrix_apply,eqn,n]
  have hs : Equiv.Perm.sign p.symm = 1 := by
    change Equiv.Perm.sign p⁻¹ = 1
    simp [sign_long p lo]
  rw [form,Matrix.det_permute',Matrix.det_diagonal,hs] at hd
  rw [peq] at signProd
  simpa using (not_lt_of_ge signProd.le) (by simpa using hd)

theorem full_determinant_exclusion (A : M) (he : E0 A)
    (h : ∀ S : Mask, S.Nonempty → S.card<5 → minor A S=0) (hd : A.det<0) : ¬ Q0 A := by
  obtain ⟨p,lo,supp⟩ := five_shape A hd.ne (short_free A h)
  exact full_cycle_not_Q0 A hd he p lo supp

#print axioms full_determinant_exclusion
end StoneFive.Pivots
