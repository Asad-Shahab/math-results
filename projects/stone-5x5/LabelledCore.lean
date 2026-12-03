import Normalize
namespace StoneFive.Pivots
open scoped Matrix BigOperators

def labelled {n : ℕ} (A : M) (C : Mask) (e : Fin n ≃ C) : Matrix (Fin n) (Fin n) ℝ :=
  A.submatrix (fun i => (e i).val) (fun i => (e i).val)

theorem det_labelled {n : ℕ} (A : M) (C : Mask) (e : Fin n ≃ C) :
    (labelled A C e).det = minor A C := by
  let _ : Fintype {i:I // i∈C} := Subtype.fintype (fun i:I => i∈C)
  exact Matrix.det_submatrix_equiv_self e (A.toSquareBlockProp (fun i => i∈C))

theorem det_list_on {n : ℕ} (A : M) (f : Fin n → I) (inj : Function.Injective f) :
    (A.submatrix f f).det = minor A (Finset.univ.image f) := by
  classical
  let C : Mask := Finset.univ.image f
  let g (i : Fin n) : C := ⟨f i,Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩⟩
  have bij : Function.Bijective g := by
    constructor
    · intro i j eqn; exact inj (congrArg Subtype.val eqn)
    · intro j; obtain ⟨i,_,hi⟩ := Finset.mem_image.mp j.2; exact ⟨i,Subtype.ext hi⟩
  exact det_labelled A C (Equiv.ofBijective g bij)

theorem local_det_zero {n : ℕ} (A : M) (C : Mask)
    (zero : ∀ T : Mask,T.Nonempty → T ⊂ C → minor A T=0)
    (f : Fin n→I) (mem : ∀ i, f i∈C) (pos : 0<n) (lt : n<C.card) :
    (A.submatrix f f).det=0 := by
  classical
  by_cases inj : Function.Injective f
  · rw [det_list_on _ _ inj]
    apply zero
    · exact ⟨_,Finset.mem_image.mpr ⟨⟨0,pos⟩,Finset.mem_univ _,rfl⟩⟩
    · apply Finset.ssubset_iff_subset_ne.mpr
      constructor
      · intro j hj; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj; exact mem _
      · intro eqn
        have h := congrArg Finset.card eqn
        rw [Finset.card_image_of_injective _ inj] at h
        simp at h; omega
  · unfold Function.Injective at inj; push Not at inj
    obtain ⟨i,j,eqn,ne⟩ := inj
    apply Matrix.det_zero_of_row_eq ne; funext l; simp [Matrix.submatrix_apply,eqn]

def nextOn {n : ℕ} (C : Mask) (e : Fin n≃C) (p : Equiv.Perm (Fin n)) (i : I) : I :=
  if h:i∈C then (e (p (e.symm ⟨i,h⟩))).val else i

theorem next_label {n : ℕ} (C : Mask) (e : Fin n≃C) (p : Equiv.Perm (Fin n)) (j : Fin n) :
    nextOn C e p (e j).val = (e (p j)).val := by simp [nextOn,(e j).property]

/-- Extends the permutation on a labelled monomial core to a row-action formula on the
ambient matrix, valid for every vector supported on the core. -/
theorem labelled_action {n : ℕ} (A : M) (C : Mask) (e : Fin n≃C) (p : Equiv.Perm (Fin n))
    (edges : ∀ i j, labelled A C e i j≠0 ↔ j=p i)
    (x : V) (off : ∀ j∉C,x j=0) (i : Fin n) :
    (A *ᵥ x) (e i).val = A (e i).val (e (p i)).val * x (e (p i)).val := by
  change ∑ j, A (e i).val j*x j = _
  apply Finset.sum_eq_single (e (p i)).val
  · intro j _ ne
    by_cases hj : j∈C
    · let k := e.symm ⟨j,hj⟩
      have hk : (e k).val = j := by simp [k]
      have neq : k ≠ p i := by intro eqn; exact ne (hk ▸ congrArg (fun u => (e u).val) eqn)
      have h0 : labelled A C e i k = 0 := by by_contra nh; exact neq ((edges i k).1 nh)
      change A (e i).val (e k).val=0 at h0
      rw [hk] at h0; simp [h0]
    · simp [off j hj]
  · simp

theorem positive_on_core {n : ℕ} (A : M) (C : Mask) (e : Fin n≃C) (p : Equiv.Perm (Fin n))
    (edges : ∀ i j, labelled A C e i j≠0 ↔ j=p i) (hn : 0<n) (he : E0 A) :
    ∃ i, 0<labelled A C e i (p i) := by
  let x : V := fun j => if j∈C then 1 else 0
  have nn : NN x := by intro j; dsimp [x]; split <;> norm_num
  have ne : x≠0 := by
    intro eqn; have h := congrFun eqn (e ⟨0,hn⟩).val; simp [x,(e _).property] at h
  obtain ⟨j,hj,hy⟩ := he x nn ne
  have mem : j ∈ C := by by_contra hh; simp [x,hh] at hj
  let i := e.symm ⟨j,mem⟩
  have eqn : (e i).val=j := by simp [i]
  have h := labelled_action A C e p edges x (fun k hk => by simp [x,hk]) i
  rw [←eqn,h] at hy
  have nz := (edges i (p i)).2 rfl
  exact ⟨i,lt_of_le_of_ne (by simpa [x,(e _).property,labelled] using hy) (Ne.symm nz)⟩

theorem adjacent_labelled {n : ℕ} (A : M) (C : Mask) (e : Fin n≃C) (p : Equiv.Perm (Fin n))
    (edges : ∀ i j, labelled A C e i j≠0 ↔ j=p i) (valid : minor A C≠0) (he : E0f A)
    (i : Fin n) (nf : p i≠i)
    (pos : 0<labelled A C e i (p i))
    (prev : ∀ j, p j=i → 0<labelled A C e j (p j))
    (neg : ∀ j, j≠i → p j≠i → labelled A C e j (p j)<0) : ¬Q0 A := by
  let f := nextOn C e p
  let b : V := fun j => A j (f j)
  have fval (j : Fin n) : f (e j).val = (e (p j)).val := next_label _ _ _ _
  have bval (j : Fin n) : b (e j).val = labelled A C e j (p j) := by
    dsimp only [b]; rw [fval]; rfl
  apply adjacent_edges_excluded A C (e i).val f b valid he (e i).property
  · rw [fval]; exact fun eqn => nf (e.injective (Subtype.ext eqn))
  · intro j hj; obtain ⟨k,hk⟩ := e.surjective ⟨j,hj⟩
    have eqn := congrArg Subtype.val hk
    change (e k).val=j at eqn; rw [←eqn,fval]; exact (e _).property
  · intro x off j hj; obtain ⟨k,hk⟩ := e.surjective ⟨j,hj⟩
    have eqn := congrArg Subtype.val hk
    change (e k).val=j at eqn; rw [←eqn,bval,fval]
    exact labelled_action _ _ _ _ edges x off k
  · rwa [bval]
  · intro j hj hji; obtain ⟨k,hk⟩ := e.surjective ⟨j,hj⟩
    have eqn := congrArg Subtype.val hk
    change (e k).val=j at eqn; rw [←eqn,fval] at hji; rw [←eqn,bval]
    exact prev k (e.injective (Subtype.ext hji))
  · intro j hj h1 h2; obtain ⟨k,hk⟩ := e.surjective ⟨j,hj⟩
    have eqn := congrArg Subtype.val hk
    change (e k).val=j at eqn; rw [←eqn] at h1 h2 ⊢; rw [fval] at h2; rw [bval]
    exact neg k (fun g => h1 (by rw [g])) (fun g => h2 (by rw [g]))

def maskSign (s : Bool) : ℤ := if s then 1 else -1

/-- The sign of a nonzero weighted determinant term can be certified by a finite Boolean mask. -/
theorem sign_product {n : ℕ} (b : Fin n→ℝ) (neg : (∏ j,b j)<0) :
    (∏ j, maskSign (decide (0<b j))) < 0 := by
  classical
  have eqn (j : Fin n) : ((maskSign (decide (0<b j)) : ℤ):ℝ)*|b j|=b j := by
    by_cases h : 0<b j
    · simp [maskSign,h,abs_of_pos h]
    · simp [maskSign,h,abs_of_nonpos (le_of_not_gt h)]
  by_contra! h
  have h' : 0≤ ∏ j, ((maskSign (decide (0<b j)):ℤ):ℝ) := by exact_mod_cast h
  have h'' := mul_nonneg h' (Finset.prod_nonneg (s:=Finset.univ) (fun j _ => abs_nonneg (b j)))
  rw [←Finset.prod_mul_distrib] at h''
  simp only [eqn] at h''
  exact (not_lt_of_ge h'') neg

#print axioms adjacent_labelled
end StoneFive.Pivots
