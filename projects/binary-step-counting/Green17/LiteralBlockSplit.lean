module
public import Green17.MultiblockSplitBounds

public section
open Matrix Filter
open scoped BigOperators Matrix.Norms.L2Operator Topology
namespace Green17.SymmetricChaos
open Green17.Flattening

@[expose] def piCutEquiv {X ι : Type*} (P : X → Prop) [DecidablePred P] :
    (X → ι) ≃ ({x // P x} → ι) × ({x // ¬P x} → ι) where
  toFun f := (fun x => f x.val, fun x => f x.val)
  invFun fg x := if h : P x then fg.1 ⟨x,h⟩ else fg.2 ⟨x,h⟩
  left_inv f := by funext x; by_cases h : P x <;> simp [h]
  right_inv fg := by ext x <;> simp [x.property]

abbrev prefixPred {q d : ℕ} (P : Fin (q+d) → Prop) (i : Fin q) :=
  P (finSumFinEquiv (Sum.inl i : Fin q ⊕ Fin d))

abbrev suffixPred {q d : ℕ} (P : Fin (q+d) → Prop) (j : Fin d) :=
  P (finSumFinEquiv (Sum.inr j : Fin q ⊕ Fin d))

@[expose] def sumCutEquiv {q d : ℕ} (P : Fin (q+d) → Prop) :
    {z : Fin q ⊕ Fin d // P (finSumFinEquiv z)} ≃ {k : Fin (q+d) // P k} :=
  finSumFinEquiv.subtypeEquiv (fun _ => Iff.rfl)

@[expose] def appendRestricted {q d : ℕ} {ι : Type*}
    (P : Fin (q+d) → Prop)
    (u : {i : Fin q // prefixPred P i} → ι)
    (v : {j : Fin d // suffixPred P j} → ι) :
    {k : Fin (q+d) // P k} → ι := fun k =>
  match (sumCutEquiv P).symm k with
  | ⟨Sum.inl i, h⟩ => u ⟨i,h⟩
  | ⟨Sum.inr j, h⟩ => v ⟨j,h⟩

theorem appendRestricted_restrict {q d : ℕ} {ι : Type*}
    (P : Fin (q+d) → Prop) (u : Fin q → ι) (v : Fin d → ι) :
    appendRestricted P (fun i => u i.val) (fun j => v j.val) =
      fun k => appendWord u v k.val := by
  funext k
  obtain ⟨⟨z,hz⟩,rfl⟩ := (sumCutEquiv P).surjective k
  have hk : ((sumCutEquiv P) ⟨z,hz⟩).val = finSumFinEquiv z := rfl
  unfold appendRestricted
  rw [Equiv.symm_apply_apply]
  change _ = appendWord u v (((sumCutEquiv P) ⟨z,hz⟩).val)
  rw [hk]
  cases z <;> simp only [appendWord, Function.comp_apply, Equiv.symm_apply_apply,
    Sum.elim_inl, Sum.elim_inr]

theorem flatten_of_block_cut {q d : ℕ} {ι : Type*}
    (P : Fin (q+d) → Prop) [DecidablePred P]
    (T : (Fin (q+d) → ι) → ℝ)
    (F : ({k // P k} → ι) → ℝ) (G : ({k // ¬P k} → ι) → ℝ)
    (hT : ∀ x, T x = F (fun k => x k.val) * G (fun k => x k.val)) :
    flatten (p := q) (r := d) T =
      reindexMatrix (piCutEquiv (prefixPred P)) (piCutEquiv (suffixPred P))
        (kroneckerReal (Matrix.of fun u v => F (appendRestricted P u v))
          (Matrix.of fun u v => G (appendRestricted (fun k => ¬P k) u v))) := by
  funext u v
  change T (appendWord u v) =
    F (appendRestricted P (fun i => u i.val) (fun j => v j.val)) *
      G (appendRestricted (fun k => ¬P k) (fun i => u i.val) (fun j => v j.val))
  rw [appendRestricted_restrict, appendRestricted_restrict, hT]

@[expose] def labeledWordEquiv {X J ι : Type*} (tag : X → J) :
    (X → ι) ≃ ((j : J) → ({x // tag x = j} → ι)) where
  toFun f j x := f x.val
  invFun f x := f (tag x) ⟨x,rfl⟩
  left_inv f := rfl
  right_inv f := by
    funext j x
    rcases x with ⟨x,h⟩
    subst j
    rfl

@[expose] def labeledTensor {X J ι : Type*} [Fintype J] (tag : X → J)
    (F : (j : J) → ({x // tag x = j} → ι) → ℝ) (z : X → ι) : ℝ :=
  ∏ j, F j (fun x => z x.val)

@[expose] noncomputable def arrayNorm {X ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι] (F : (X → ι) → ℝ) : ℝ :=
  Real.sqrt (∑ z, F z ^ 2)

theorem arrayNorm_labeledTensor {X J ι : Type*} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] [Fintype ι]
    (tag : X → J) (F : (j : J) → ({x // tag x = j} → ι) → ℝ) :
    arrayNorm (labeledTensor tag F) = ∏ j, arrayNorm (F j) := by
  classical
  unfold arrayNorm
  rw [← Real.sqrt_prod]
  · congr 1
    rw [Fintype.prod_sum]
    apply Fintype.sum_equiv (labeledWordEquiv tag)
    intro z
    unfold labeledTensor
    rw [Finset.prod_pow]
    rfl
  · exact fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)

abbrev otherTag {X J : Type*} (tag : X → J) (j : J) :
    {x // tag x ≠ j} → {k // k ≠ j} := fun x => ⟨tag x.val,x.property⟩

@[expose] def remainingFactor {X J ι : Type*} [Fintype J] [DecidableEq J]
    (tag : X → J) (F : (j : J) → ({x // tag x = j} → ι) → ℝ) (j : J)
    (z : {x // tag x ≠ j} → ι) : ℝ :=
  ∏ k : {k // k ≠ j}, F k.val (fun x => z ⟨x.val, x.property.trans_ne k.property⟩)

theorem labeledTensor_at_block {X J ι : Type*} [Fintype J] [DecidableEq J]
    (tag : X → J) (F : (j : J) → ({x // tag x = j} → ι) → ℝ) (j : J) (z : X → ι) :
    labeledTensor tag F z = F j (fun x => z x.val) * remainingFactor tag F j (fun x => z x.val) := by
  unfold labeledTensor remainingFactor
  have hh := Finset.prod_subtype_eq_prod_filter (s := (Finset.univ : Finset J))
    (p := fun k => k ≠ j) (fun k => F k (fun x => z x.val))
  simp only [Finset.subtype_univ, Finset.filter_ne'] at hh
  rw [hh]
  exact (Finset.mul_prod_erase (s := Finset.univ) (f := fun k => F k (fun x => z x.val))
    (Finset.mem_univ j)).symm

@[expose] noncomputable def leftBlockMatrix {q d : ℕ} {ι : Type*} (P : Fin (q+d) → Prop)
    (F : ({k // P k} → ι) → ℝ) :
    Matrix ({i : Fin q // prefixPred P i} → ι) ({j : Fin d // suffixPred P j} → ι) ℝ :=
  Matrix.of fun u v => F (appendRestricted P u v)

@[expose] noncomputable def middleBlockMatrix {q d : ℕ} {ι : Type*} (P : Fin (q+d) → Prop)
    [DecidablePred P] (A : (Fin d → ι) → ℝ) :
    Matrix ({j : Fin d // suffixPred P j} → ι) ({j : Fin d // ¬suffixPred P j} → ι) ℝ :=
  Matrix.of fun u v => A ((piCutEquiv (suffixPred P)).symm (u,v))

theorem fullFixed_eq_three_matrix {q d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Fin (q+d) → Prop) [DecidablePred P]
    (A : (Fin d → ι) → ℝ) (T : (Fin (q+d) → ι) → ℝ) (σ : Equiv.Perm (Fin (q+d)))
    (F : ({k // P k} → ι) → ℝ) (G : ({k // ¬P k} → ι) → ℝ)
    (hT : ∀ z, T (z ∘ σ) = F (fun k => z k.val) * G (fun k => z k.val))
    (u : Fin q → ι) :
    fullFixed A T σ u =
      (leftBlockMatrix P F * middleBlockMatrix P A * (leftBlockMatrix (fun k => ¬P k) G)ᵀ)
        ((piCutEquiv (prefixPred P)) u).1 ((piCutEquiv (prefixPred P)) u).2 := by
  classical
  unfold fullFixed
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (piCutEquiv (suffixPred P))
  intro w
  simp only [leftBlockMatrix, middleBlockMatrix, Matrix.of_apply]
  rw [hT]
  have hw : (piCutEquiv (suffixPred P)).symm
      (((piCutEquiv (suffixPred P)) w).1, ((piCutEquiv (suffixPred P)) w).2) = w :=
    (piCutEquiv (suffixPred P)).symm_apply_apply w
  rw [hw]
  change _ = F (appendRestricted P (fun i => u i.val) (fun j => w j.val)) * A w *
    G (appendRestricted (fun k => ¬P k) (fun i => u i.val) (fun j => w j.val))
  rw [appendRestricted_restrict, appendRestricted_restrict]
  ring

theorem wordNorm_fullFixed_eq_hs_three {q d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Fin (q+d) → Prop) [DecidablePred P]
    (A : (Fin d → ι) → ℝ) (T : (Fin (q+d) → ι) → ℝ) (σ : Equiv.Perm (Fin (q+d)))
    (F : ({k // P k} → ι) → ℝ) (G : ({k // ¬P k} → ι) → ℝ)
    (hT : ∀ z, T (z ∘ σ) = F (fun k => z k.val) * G (fun k => z k.val)) :
    wordNorm (fullFixed A T σ) =
      hsNorm (leftBlockMatrix P F * middleBlockMatrix P A * (leftBlockMatrix (fun k => ¬P k) G)ᵀ) := by
  classical
  unfold wordNorm hsNorm
  congr 1
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (piCutEquiv (prefixPred P)) _ _
    (fun u => congrArg (· ^ 2) (fullFixed_eq_three_matrix P A T σ F G hT u))

theorem hsNorm_middleBlock {q d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Fin (q+d) → Prop) [DecidablePred P] (A : (Fin d → ι) → ℝ) :
    hsNorm (middleBlockMatrix P A) = wordNorm A := by
  unfold hsNorm wordNorm
  congr 1
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (piCutEquiv (suffixPred P)).symm _ _ (fun _ => rfl)

@[expose] def appendRestrictedEquiv {q d : ℕ} {ι : Type*} (P : Fin (q+d) → Prop) :
    (({i : Fin q // prefixPred P i} → ι) × ({j : Fin d // suffixPred P j} → ι)) ≃
      ({k : Fin (q+d) // P k} → ι) where
  toFun uv := appendRestricted P uv.1 uv.2
  invFun f :=
    (fun i => f (sumCutEquiv P ⟨Sum.inl i.val,i.property⟩),
      fun j => f (sumCutEquiv P ⟨Sum.inr j.val,j.property⟩))
  left_inv uv := by
    apply Prod.ext <;> funext i <;> simp only [appendRestricted,Equiv.symm_apply_apply]
  right_inv f := by
    funext k
    obtain ⟨⟨z,hz⟩,rfl⟩ := (sumCutEquiv P).surjective k
    simp only [appendRestricted,Equiv.symm_apply_apply]
    cases z <;> rfl

theorem hsNorm_leftBlock {q d : ℕ} {ι : Type*} [Fintype ι] (P : Fin (q+d) → Prop)
    [DecidablePred P] (F : ({k // P k} → ι) → ℝ) :
    hsNorm (leftBlockMatrix P F) = arrayNorm F := by
  unfold hsNorm arrayNorm
  congr 1
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (appendRestrictedEquiv P) _ _ (fun _ => rfl)

theorem norm_fullFixed_eq_bound_of_cut {q d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Fin (q+d) → Prop) [DecidablePred P]
    (A : (Fin d → ι) → ℝ) (T : (Fin (q+d) → ι) → ℝ) (σ : Equiv.Perm (Fin (q+d)))
    (F : ({k // P k} → ι) → ℝ) (G : ({k // ¬P k} → ι) → ℝ)
    (hT : ∀ z, T (z ∘ σ) = F (fun k => z k.val) * G (fun k => z k.val)) :
    ‖chaosL2 (fullFixed A T σ)‖ ≤ Real.sqrt (q.factorial : ℝ) *
      (‖leftBlockMatrix P F‖ * ‖middleBlockMatrix P A‖ * arrayNorm G) := by
  apply (norm_chaosL2_le _).trans
  rw [wordNorm_fullFixed_eq_hs_three P A T σ F G hT]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  refine (hsNorm_contraction_le _ _).trans ?_
  rw [hsNorm_leftBlock (fun k => ¬P k) G]
  exact mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (Real.sqrt_nonneg _)

theorem arrayNorm_relabel {X Y ι : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype ι] (e : X ≃ Y) (F : (X → ι) → ℝ) :
    arrayNorm (fun u : Y → ι => F (u ∘ e)) = arrayNorm F := by
  unfold arrayNorm
  congr 1
  exact Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl ι)) _ _ (fun _ => rfl)

@[expose] def otherFiberEquiv {X J : Type*} (tag : X → J) (j : J) (k : {k // k ≠ j}) :
    {x // tag x = k.val} ≃ {x : {x // tag x ≠ j} // otherTag tag j x = k} where
  toFun x := ⟨⟨x.val, x.property.trans_ne k.property⟩, Subtype.ext x.property⟩
  invFun x := ⟨x.val.val, congrArg Subtype.val x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem arrayNorm_remainingFactor {X J ι : Type*} [Fintype X] [DecidableEq X]
    [Fintype J] [DecidableEq J] [Fintype ι]
    (tag : X → J) (F : (j : J) → ({x // tag x = j} → ι) → ℝ) (j : J) :
    arrayNorm (remainingFactor tag F j) = ∏ k : {k // k ≠ j}, arrayNorm (F k.val) := by
  let G (k : {k // k ≠ j}) (u : {x : {x // tag x ≠ j} // otherTag tag j x = k} → ι) :=
    F k.val (u ∘ otherFiberEquiv tag j k)
  have h : remainingFactor tag F j = labeledTensor (otherTag tag j) G := rfl
  rw [h,arrayNorm_labeledTensor]
  exact Finset.prod_congr rfl (fun k _ => arrayNorm_relabel (otherFiberEquiv tag j k) _)

theorem unmatched_slot_split {q d : ℕ} {J : Type*} (hd : 0 < d)
    (tag : Fin (q+d) → J)
    (hun : ¬ ∃ j, ∀ x, tag x = j ↔ suffixSlot (q := q) (r := d) x) :
    ∃ j, (∃ i : Fin d, suffixPred (fun x => tag x = j) i) ∧
      ((∃ i : Fin q, prefixPred (fun x => tag x = j) i) ∨
       (∃ i : Fin d, ¬suffixPred (fun x => tag x = j) i)) := by
  classical
  let i : Fin d := ⟨0,hd⟩
  let j := tag (finSumFinEquiv (Sum.inr i : Fin q ⊕ Fin d))
  refine ⟨j,⟨i,rfl⟩,?_⟩
  by_contra! h
  apply hun
  refine ⟨j,fun x => ?_⟩
  obtain ⟨z,rfl⟩ := finSumFinEquiv.surjective x
  cases z with
  | inl v => exact iff_of_false (h.1 v) (suffixSlot_not_inl v)
  | inr w => exact iff_of_true (h.2 w) (suffixSlot_inr w)

theorem tendsto_fullFixed_labeled_unmatched {S J : Type*}
    [Fintype J] [DecidableEq J] {l : Filter S} {ι : S → Type*}
    [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)] {q d : ℕ} (hd : 0 < d)
    {A : (s : S) → (Fin d → ι s) → ℝ} {T : (s : S) → (Fin (q+d) → ι s) → ℝ}
    (σ : Equiv.Perm (Fin (q+d))) (tag : Fin (q+d) → J)
    (F : (s : S) → (j : J) → ({x // tag x = j} → ι s) → ℝ)
    (hT : ∀ s z, T s (z ∘ σ) = labeledTensor tag (F s) z)
    (hun : ¬ ∃ j, ∀ x, tag x = j ↔ suffixSlot (q := q) (r := d) x)
    {CA : ℝ} (hCA : 0 ≤ CA) (CF : J → ℝ) (hCF : ∀ j, 0 ≤ CF j)
    (ha : ∀ᶠ s in l, wordNorm (A s) ≤ CA)
    (hf : ∀ᶠ s in l, ∀ j, arrayNorm (F s j) ≤ CF j)
    (hopOld : ∀ j, (∃ i : Fin q, prefixPred (fun x => tag x = j) i) →
      (∃ i : Fin d, suffixPred (fun x => tag x = j) i) →
      Tendsto (fun s => ‖leftBlockMatrix (fun x => tag x = j) (F s j)‖) l (𝓝 0))
    (hopNew : ∀ j, (∃ i : Fin d, suffixPred (fun x => tag x = j) i) →
      (∃ i : Fin d, ¬suffixPred (fun x => tag x = j) i) →
      Tendsto (fun s => ‖middleBlockMatrix (fun x => tag x = j) (A s)‖) l (𝓝 0)) :
    Tendsto (fun s => ‖chaosL2 (fullFixed (A s) (T s) σ)‖) l (𝓝 0) := by
  obtain ⟨j,hi,ho | hj⟩ := unmatched_slot_split hd tag hun
  · let R : ℝ := ∏ k : {k // k ≠ j}, CF k.val
    have ht := ((hopOld j ho hi).mul (tendsto_const_nhds (x := CA*R))).const_mul
      (Real.sqrt (q.factorial : ℝ))
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa only [zero_mul,mul_zero] using ht)
    filter_upwards [ha,hf] with s hs hsF
    let P (x : Fin (q+d)) := tag x = j
    have hp : ∀ z, T s (z ∘ σ) =
        F s j (fun k : {x // P x} => z k.val) *
          remainingFactor tag (F s) j (fun k => z k.val) :=
      fun z => (hT s z).trans (labeledTensor_at_block tag (F s) j z)
    apply (norm_fullFixed_eq_bound_of_cut P _ _ _ (F s j) (remainingFactor tag (F s) j) hp).trans
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply mul_le_mul
    · exact (opNorm_le_hsNorm _).trans ((hsNorm_middleBlock P (A s)).le.trans hs)
    · rw [arrayNorm_remainingFactor]
      exact Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => hsF _)
    · exact Real.sqrt_nonneg _
    · exact hCA
  · let R : ℝ := ∏ k : {k // k ≠ j}, CF k.val
    have ht := ((hopNew j hi hj).mul (tendsto_const_nhds (x := CF j*R))).const_mul
      (Real.sqrt (q.factorial : ℝ))
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa only [zero_mul,mul_zero] using ht)
    filter_upwards [hf] with s hsF
    let P (x : Fin (q+d)) := tag x = j
    have hp : ∀ z, T s (z ∘ σ) =
        F s j (fun k : {x // P x} => z k.val) *
          remainingFactor tag (F s) j (fun k => z k.val) :=
      fun z => (hT s z).trans (labeledTensor_at_block tag (F s) j z)
    apply (norm_fullFixed_eq_bound_of_cut P _ _ _ (F s j) (remainingFactor tag (F s) j) hp).trans
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    rw [mul_comm ‖leftBlockMatrix P (F s j)‖, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply mul_le_mul
    · exact (opNorm_le_hsNorm _).trans ((hsNorm_leftBlock P (F s j)).le.trans (hsF j))
    · rw [arrayNorm_remainingFactor]
      exact Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => hsF _)
    · exact Real.sqrt_nonneg _
    · exact hCF j

#print axioms tendsto_fullFixed_labeled_unmatched
#print axioms unmatched_slot_split
#print axioms arrayNorm_remainingFactor
#print axioms norm_fullFixed_eq_bound_of_cut
#print axioms wordNorm_fullFixed_eq_hs_three
#print axioms arrayNorm_labeledTensor
#print axioms labeledTensor_at_block
#print axioms flatten_of_block_cut
end Green17.SymmetricChaos
