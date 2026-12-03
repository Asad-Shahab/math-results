import FiveCore
import Mathlib.Tactic.FinCases
open scoped symmDiff
namespace StoneFive.Pivots
open scoped Matrix

private theorem forced {A : M} (he : E0 A) {q z w : V} {i : I}
    (eqn : w=A *ᵥ z+q) (hz : NN z) (hw : NN w) (hc : Compl z w)
    (hi : q i<0) (ho : ∀ j, j≠i → 0<q j) : 0<z i := by
  by_cases zz : z=0
  · subst z; simp at eqn
    exact ((not_lt_of_ge (hw i)) (eqn ▸ hi)).elim
  obtain ⟨j,hp,hn⟩ := he z hz zz
  by_cases h : j=i
  · simpa only [h] using hp
  · have yj := (mul_eq_zero.mp (hc j)).resolve_left hp.ne'
    rw [eqn,Pi.add_apply] at yj
    linarith [ho j h]

/-- An original-frame test for a core with two adjacent positive edges.
The proof exchanges the coordinates of an actual complementary pair. -/
theorem adjacent_test (A : M) (S : Mask) (i : I) (x : V)
    (valid : minor A S ≠ 0) (hE : E0f A) (hi : i ∈ S) (hxi : x i = -1)
    (hpos : ∀ j ∈ S, j≠i → 0<x j) (hoff : ∀ j ∉ S, x j=0)
    (hAx : 0<(A *ᵥ x) i) (hother : ∀ j ∈ S, j≠i → (A *ᵥ x) j<0)
    (hcol : ∀ j ∈ S, 0≤A j i) : ¬ Q0 A := by
  classical
  intro HQ
  let B := ppt A S
  have P : IsPivot A S B := ppt_spec A S valid
  let w0 : V := fun j => if j ∈ S then 0 else 1 + |A j i| + |(A *ᵥ x) j|
  let q := w0 - A *ᵥ x
  let q' := mix S w0 x
  have qo (j : I) (h : j ∉ S) : 0 < w0 j - (A *ᵥ x) j := by
    dsimp [w0]; rw [ite_eq_right h]; linarith [abs_nonneg (A j i),le_abs_self ((A *ᵥ x) j)]
  have wo (j : I) (h : j ∉ S) : 0 < w0 j := by
    dsimp [w0]; rw [ite_eq_right h]; linarith [abs_nonneg (A j i),abs_nonneg ((A *ᵥ x) j)]
  have qi : q i<0 := by simpa [q,w0,hi] using hAx
  have qi' : q' i<0 := by simp [q',mix,hi,hxi]
  have others (j : I) (hne : j≠i) : 0<q j := by
    by_cases hj : j ∈ S
    · simpa [q,w0,hj] using hother j hj hne
    · exact qo j hj
  have others' (j : I) (hne : j≠i) : 0<q' j := by
    by_cases hj : j ∈ S
    · simpa [q',mix,hj] using hpos j hj hne
    · simpa [q',mix,hj] using wo j hj
  let zf : V := x+Pi.single i 1
  have znn : NN zf := by
    intro j
    by_cases e : j=i
    · subst j; simp [zf,hxi]
    · by_cases hj : j ∈ S
      · simpa [zf,Pi.single_eq_of_ne e] using (hpos j hj e).le
      · simp [zf,Pi.single_eq_of_ne e,hoff j hj]
  have wnn : NN (A *ᵥ zf+q) := by
    intro j; change 0 ≤ (A *ᵥ (x+Pi.single i 1)) j + (w0 j-(A *ᵥ x) j)
    rw [Matrix.mulVec_add,Matrix.mulVec_single_one,Pi.add_apply]
    change 0≤ (A *ᵥ x) j + A j i + (w0 j - (A *ᵥ x) j)
    by_cases hj : j ∈ S
    · simp [w0,hj]; linarith [hcol j hj]
    · simp [w0,hj]; linarith [neg_abs_le (A j i),abs_nonneg ((A *ᵥ x) j)]
  obtain ⟨z,hz,hw,hc⟩ := HQ q ⟨zf,znn,wnn⟩
  let w := A *ᵥ z + q
  have zi := forced (hE _ _ (empty_pivot A)) (w:=w) rfl hz hw hc qi others
  have dif : w-w0 = A *ᵥ (z-x) := by simp only [w,q,Matrix.mulVec_sub]; abel
  have transformed := (P _ _).mp dif
  have orig0 : mix S x w0 = 0 := by
    funext j; by_cases hj : j∈S <;> simp [mix,w0,hj,hoff]
  have sw (x₁ x₂ y₁ y₂ : V) : mix S (x₁-x₂) (y₁-y₂) = mix S x₁ y₁ - mix S x₂ y₂ := by
    funext j; by_cases hj : j∈S <;> simp [mix,hj]
  rw [sw,sw,orig0,sub_zero] at transformed
  have out : mix S w z = B *ᵥ mix S z w + q' := sub_eq_iff_eq_add.mp transformed
  have un : NN (mix S z w) := by
    intro j; by_cases hj : j∈S
    · simpa only [mix,ite_eq_left hj] using hw j
    · simpa only [mix,ite_eq_right hj] using hz j
  have vn : NN (mix S w z) := by
    intro j; by_cases hj : j∈S
    · simpa only [mix,ite_eq_left hj] using hz j
    · simpa only [mix,ite_eq_right hj] using hw j
  have cn : Compl (mix S z w) (mix S w z) := by
    intro j; by_cases hj : j∈S
    · simpa only [mix,ite_eq_left hj,mul_comm] using hc j
    · simpa only [mix,ite_eq_right hj] using hc j
  have wi := forced (hE _ _ P) out un vn cn qi' others'
  have pos : 0<w i := by simpa [mix,hi] using wi
  exact (mul_pos zi pos).ne' (hc i)

theorem minor_univ (A : M) : minor A Finset.univ = A.det := by
  have g : G A Finset.univ = A := by ext i j; simp [G,rows]
  rw [←det_G,g]

theorem minor_single (A : M) (i : I) : minor A {i}= A i i := by
  let e : Unique {j : I // j ∈ ({i}:Mask)} :=
    { default := ⟨i,by simp⟩, uniq := fun j => Subtype.ext (Finset.mem_singleton.mp j.2) }
  let _ := e
  let _ : Fintype {j:I // j∈({i}:Mask)} := Subtype.fintype (fun j:I => j∈({i}:Mask))
  unfold minor
  rw [Matrix.det_unique]
  rfl

theorem diag_nonneg {A : M} (h : E0 A) (i : I) : 0≤ A i i := by
  let z : V := Pi.single i 1
  have nz : z≠0 := by intro e; have g := congrFun e i; simp [z] at g
  obtain ⟨j,hp,hn⟩ := h z (fun j => by by_cases eqn : j=i <;> simp [z,eqn,Pi.single_eq_of_ne]) nz
  have e : j=i := by by_contra ne; simp [z,Pi.single_eq_of_ne ne] at hp
  subst j
  simpa [z,Matrix.mulVec_single_one] using hn

/-- Reindexing the two-by-two principal minor at arbitrary distinct labels. -/
theorem minor_pair (A : M) (i j : I) (ne : i≠j) :
    minor A {i,j}=A i i*A j j - A i j*A j i := by
  classical
  let S : Mask := {i,j}
  let f : Fin 2 → I := ![i,j]
  have mem (k : Fin 2) : f k ∈ S := by fin_cases k <;> simp [f,S]
  let g : Fin 2 → {k:I // k∈S} := fun k => ⟨f k,mem k⟩
  have bij : Function.Bijective g := by
    constructor
    · intro x y h; have eqn := congrArg Subtype.val h
      fin_cases x <;> fin_cases y <;> simp_all [g,f,ne.symm]
    · intro k
      have e : (k:I)=i ∨ (k:I)=j := (Finset.mem_insert.mp k.2).imp_right Finset.mem_singleton.mp
      rcases e with e|e
      · exact ⟨0,Subtype.ext e.symm⟩
      · exact ⟨1,Subtype.ext e.symm⟩
  let E := Equiv.ofBijective g bij
  let _ : Fintype {k:I // k∈S} := Subtype.fintype (fun k:I => k∈S)
  have d := Matrix.det_submatrix_equiv_self E (A.toSquareBlockProp (fun k=>k∈S))
  rw [Matrix.det_fin_two] at d
  exact d.symm

theorem two_core_impossible (A : M) (i j : I) (ne : i≠j)
    (di : A i i=0) (dj : A j j=0) (neg : minor A {i,j}<0) (he : E0f A) : ¬ Q0 A := by
  have hn := neg
  rw [minor_pair A i j ne,di,dj] at hn
  have prod : 0<A i j*A j i := by linarith
  have po : 0<A i j ∧ 0<A j i := by
    rcases (mul_pos_iff.mp prod) with pos|bad
    · exact pos
    · let u : V := Pi.single i 1+Pi.single j 1
      have un : NN u := by
        intro k; by_cases ei : k=i <;> by_cases ej : k=j <;> simp [u,Pi.single_eq_of_ne,ei,ej,ne,ne.symm] at *
      have nz : u≠0 := by intro e; have g := congrFun e i; simp [u,ne,Pi.single_eq_of_ne] at g
      obtain ⟨k,hk,hv⟩ := he ∅ A (empty_pivot A) u un nz
      rw [show u=Pi.single i 1+Pi.single j 1 from rfl,Matrix.mulVec_add,Matrix.mulVec_single_one,
        Matrix.mulVec_single_one,Pi.add_apply] at hv
      by_cases e : k=i
      · subst k; change 0 ≤ A i i + A i j at hv; linarith [bad.1]
      by_cases e' : k=j
      · subst k; change 0 ≤ A j i + A j j at hv; linarith [bad.2]
      simp [u,Pi.single_eq_of_ne e,Pi.single_eq_of_ne e'] at hk
  let x : V := Pi.single j 1 - Pi.single i 1
  apply adjacent_test A {i,j} i x neg.ne he (by simp)
  · simp [x,Pi.single_eq_of_ne ne]
  · intro k hk n; simp at hk; rcases hk with h|h
    · exact (n h).elim
    · subst k; simp [x,Pi.single_eq_of_ne ne.symm]
  · intro k hk; simp at hk; simp [x,Pi.single_eq_of_ne hk.1,Pi.single_eq_of_ne hk.2]
  · simpa [x,Matrix.mulVec_sub,di] using po.1
  · intro k hk n; simp at hk; rcases hk with h|h
    · exact (n h).elim
    · subst k; simpa [x,Matrix.mulVec_sub,dj] using po.2
  · intro k hk; simp at hk; rcases hk with h|h
    · simpa only [h,di] using (le_refl (0:ℝ))
    · simpa only [h] using po.2.le

#print axioms adjacent_test
#print axioms two_core_impossible

/-- A counterexample, under the actual original hypotheses, has a global minimum
negative order three or four. Every nonempty proper core minor vanishes. -/
theorem reduce_to_three_or_four (A : M) (he : E0f A) (hq : Q0 A) (hn : ¬P0 A) :
    ∃ (R : Mask) (B : M) (C : Mask), IsPivot A R B ∧ E0f B ∧ Q0 B ∧
      minor B C<0 ∧ (C.card=3 ∨ C.card=4) ∧
      (∀ T : Mask, T.Nonempty → T ⊂ C → minor B T=0) ∧
      (∀ T : Mask, T.card<C.card → (C ∆ T).card<C.card → minor B T=0) := by
  obtain ⟨R,B,C,p,neg,least⟩ := least_negative_frame hn
  have be := E0f_pivot p he
  have bq := Q0_pivot p hq
  have pr := proper_core_minors_zero p neg least
  have zero : C.card≠0 := by
    intro h; rw [Finset.card_eq_zero.mp h,minor_empty] at neg; norm_num at neg
  have one : C.card≠1 := by
    intro h; obtain ⟨i,eqn⟩ := Finset.card_eq_one.mp h
    rw [eqn,minor_single] at neg; exact (not_lt_of_ge (diag_nonneg (he _ _ p) i)) neg
  have two : C.card≠2 := by
    intro h; obtain ⟨i,j,ne,eqn⟩ := Finset.card_eq_two.mp h; subst C
    have di := pr {i} (by simp) (Finset.ssubset_iff_subset_ne.mpr ⟨by simp, fun e => by have c := congrArg Finset.card e; simp [ne] at c⟩)
    have dj := pr {j} (by simp) (Finset.ssubset_iff_subset_ne.mpr ⟨by simp, fun e => by have c := congrArg Finset.card e; simp [ne] at c⟩)
    rw [minor_single] at di dj
    exact two_core_impossible B i j ne di dj neg be bq
  have five : C.card≠5 := by
    intro h; have e : C=Finset.univ := C.eq_univ_of_card (by simpa using h)
    subst C
    rw [minor_univ] at neg
    apply full_determinant_exclusion B (he _ _ p) _ neg bq
    intro T nonempty lt
    apply pr T nonempty
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.subset_univ _,?_⟩
    intro eqn; subst T; simp at lt
  have bound : C.card≤5 := by simpa using C.card_le_univ
  exact ⟨R,B,C,p,be,bq,neg,by omega,pr,zero_of_two_small p neg least⟩

#print axioms reduce_to_three_or_four


/-- Arbitrary outside rows and columns are allowed. Within S each row has a single
specified edge. At the distinguished vertex the incoming and outgoing weights are
positive and all other core weights are negative. -/
theorem adjacent_edges_excluded (A : M) (S : Mask) (i : I) (p : I→I) (b : V)
    (valid : minor A S≠0) (he : E0f A) (hi : i∈S) (nfix : p i≠i)
    (closed : ∀ j∈S, p j∈S)
    (row : ∀ x : V, (∀ j∉S, x j=0) → ∀ j∈S, (A *ᵥ x) j=b j*x (p j))
    (pos : 0<b i) (prev : ∀ j∈S, p j=i → 0<b j)
    (neg : ∀ j∈S, j≠i → p j≠i → b j<0) : ¬ Q0 A := by
  let x : V := fun j => if j=i then -1 else if j∈S then 1 else 0
  have off (j : I) (hj : j∉S) : x j=0 := by
    have e : j≠i := by intro eqn; exact hj (eqn ▸ hi)
    simp [x,e,hj]
  apply adjacent_test A S i x valid he hi (by simp [x])
  · intro j hj n; simp [x,n,hj]
  · exact off
  · rw [row x off i hi]; simpa [x,nfix,closed i hi] using pos
  · intro j hj n
    rw [row x off j hj]
    by_cases eqn : p j=i
    · simpa [x,eqn] using prev j hj eqn
    · simpa [x,eqn,closed j hj] using neg j hj n eqn
  · intro j hj
    have a := row (Pi.single i 1) (fun k hk => by
      apply Pi.single_eq_of_ne
      intro e; exact hk (e ▸ hi)) j hj
    rw [Matrix.mulVec_single_one] at a
    change A j i = _ at a
    rw [a]
    by_cases eqn : p j=i
    · simpa [eqn] using (prev j hj eqn).le
    · simp [Pi.single_eq_of_ne eqn]

#print axioms adjacent_edges_excluded

end StoneFive.Pivots


