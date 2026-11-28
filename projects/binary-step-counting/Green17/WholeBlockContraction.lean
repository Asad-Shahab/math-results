module
public import Green17.PrimitivePair
public import Green17.TensorSymmetrization

public section
open scoped BigOperators
namespace Green17.SymmetricChaos

variable {X : Type*} {P Q : X → Prop} [DecidablePred P] [DecidablePred Q]

abbrev CutPerm (P Q : X → Prop) :=
  {g : Equiv.Perm X // ∀ x, P x ↔ Q (g x)}

omit [DecidablePred P] [DecidablePred Q] in
theorem cutPerm_not (g : CutPerm P Q) : ∀ x, ¬ P x ↔ ¬ Q (g.val x) :=
  fun x => not_congr (g.property x)

@[expose] def cutPermEquiv : CutPerm P Q ≃
    ({x // P x} ≃ {x // Q x}) × ({x // ¬P x} ≃ {x // ¬Q x}) where
  toFun g := (g.val.subtypeEquiv g.property, g.val.subtypeEquiv (cutPerm_not g))
  invFun ef := ⟨Equiv.subtypeCongr ef.1 ef.2, fun x => by
    by_cases hx : P x
    · have h : Q (Equiv.subtypeCongr ef.1 ef.2 x) := by
        simp only [Equiv.subtypeCongr, Equiv.trans_apply,
          Equiv.sumCompl_symm_apply_of_pos hx, Equiv.sumCongr_apply, Sum.map_inl]
        exact (ef.1 ⟨x,hx⟩).property
      exact iff_of_true hx h
    · have h : ¬ Q (Equiv.subtypeCongr ef.1 ef.2 x) := by
        simp only [Equiv.subtypeCongr, Equiv.trans_apply,
          Equiv.sumCompl_symm_apply_of_neg hx, Equiv.sumCongr_apply, Sum.map_inr]
        exact (ef.2 ⟨x,hx⟩).property
      exact iff_of_false hx h⟩
  left_inv g := by
    apply Subtype.ext
    ext x
    by_cases hx : P x
    · simp [Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_pos hx]
    · simp [Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_neg hx]
  right_inv ef := by
    apply Prod.ext
    · ext x
      simp [Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_pos x.property]
    · ext x
      simp [Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_neg x.property]

theorem card_cutPerm [Fintype X] [DecidableEq X]
    (e : {x // P x} ≃ {x // Q x}) (f : {x // ¬P x} ≃ {x // ¬Q x}) :
    Fintype.card (CutPerm P Q) =
      (Fintype.card {x // P x}).factorial * (Fintype.card {x // ¬P x}).factorial := by
  rw [Fintype.card_congr cutPermEquiv, Fintype.card_prod, Fintype.card_equiv e, Fintype.card_equiv f]

theorem whole_block_factor {q r : ℕ} :
    slotFactor 0 q r * ((r.factorial : ℝ) * (q.factorial : ℝ)) / ((q+r).factorial : ℝ) =
      (r.factorial : ℝ) := by
  unfold slotFactor
  simp only [Nat.zero_add, Nat.choose_self, Nat.cast_one, one_mul]
  have hNat := Nat.add_choose_mul_factorial_mul_factorial q r
  have h : ((q+r).choose r : ℝ) * (q.factorial : ℝ) * (r.factorial : ℝ) =
      ((q+r).factorial : ℝ) := by exact_mod_cast hNat
  have hh : ((q+r).factorial : ℝ) ≠ 0 := by positivity
  rw [div_eq_iff hh, ← h]
  ring

section Standard
@[expose] def suffixSlot {q r : ℕ} (x : Fin (q+r)) : Prop :=
  ∃ i : Fin r, finSumFinEquiv (Sum.inr i : Fin q ⊕ Fin r) = x

instance suffixSlot_decidable {q r : ℕ} : DecidablePred (@suffixSlot q r) := by
  unfold suffixSlot
  infer_instance

@[simp] theorem suffixSlot_inr {q r : ℕ} (i : Fin r) :
    suffixSlot (q := q) (finSumFinEquiv (Sum.inr i)) := ⟨i,rfl⟩

@[simp] theorem suffixSlot_not_inl {q r : ℕ} (i : Fin q) :
    ¬ suffixSlot (r := r) (finSumFinEquiv (Sum.inl i)) := by
  rintro ⟨j,h⟩
  exact Sum.inr_ne_inl (finSumFinEquiv.injective h)

@[expose] noncomputable def suffixEquiv {q r : ℕ} :
    Fin r ≃ {x : Fin (q+r) // suffixSlot (q := q) (r := r) x} :=
  Equiv.ofBijective (fun i => ⟨finSumFinEquiv (Sum.inr i), suffixSlot_inr i⟩)
    ⟨fun _ _ h => Sum.inr.inj (finSumFinEquiv.injective (congrArg Subtype.val h)),
      fun ⟨_,i,hi⟩ => ⟨i, Subtype.ext hi⟩⟩

@[expose] noncomputable def prefixEquiv {q r : ℕ} :
    Fin q ≃ {x : Fin (q+r) // ¬ suffixSlot (q := q) (r := r) x} :=
  Equiv.ofBijective (fun i => ⟨finSumFinEquiv (Sum.inl i), suffixSlot_not_inl i⟩) (by
    constructor
    · intro i j h
      exact Sum.inl.inj (finSumFinEquiv.injective (congrArg Subtype.val h))
    · intro y
      obtain ⟨j,hj⟩ := finSumFinEquiv.surjective y.val
      cases j with
      | inl j => exact ⟨j, Subtype.ext hj⟩
      | inr j => exact False.elim (y.property ⟨j,hj⟩))

theorem standardCut_card {q r : ℕ} :
    Fintype.card (CutPerm (@suffixSlot q r) (@suffixSlot q r)) = r.factorial * q.factorial := by
  let p := @suffixSlot q r
  calc
    _ = Fintype.card (Equiv.Perm {x // p x} × Equiv.Perm {x // ¬ p x}) :=
      Fintype.card_congr (cutPermEquiv (P := p) (Q := p))
    _ = _ := by
      rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm]
      have hh := Fintype.card_congr (suffixEquiv (q := q) (r := r))
      have hk := Fintype.card_congr (prefixEquiv (q := q) (r := r))
      simp only [Fintype.card_fin] at hh hk
      change _ = r.factorial * q.factorial
      have h₁ : Fintype.card {x // p x} = r := hh.symm
      have h₂ : Fintype.card {x // ¬ p x} = q := hk.symm
      rw [h₁,h₂]
end Standard

section Whole
open HermiteProduct
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

@[expose] def splitPerm {q r : ℕ} (σ : Equiv.Perm (Fin q)) (τ : Equiv.Perm (Fin r)) :
    Equiv.Perm (Fin (q+r)) :=
  Equiv.permCongr finSumFinEquiv (Equiv.sumCongr σ τ)

theorem splitPerm_suffix_iff {q r : ℕ} (σ : Equiv.Perm (Fin q)) (τ : Equiv.Perm (Fin r))
    (x : Fin (q+r)) : suffixSlot (q := q) (r := r) x ↔ suffixSlot (q := q) (r := r) (splitPerm σ τ x) := by
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective x
  cases j <;> simp only [splitPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply,
    Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, suffixSlot_not_inl, suffixSlot_inr]

theorem splitPerm_injective {q r : ℕ} :
    Function.Injective (fun στ : Equiv.Perm (Fin q) × Equiv.Perm (Fin r) => splitPerm στ.1 στ.2) := by
  intro a b h
  apply Prod.ext
  · apply Equiv.ext
    intro i
    have hi := congrArg (fun σ : Equiv.Perm (Fin (q+r)) =>
      σ (finSumFinEquiv (Sum.inl i))) h
    simp only [splitPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply,
      Equiv.sumCongr_apply, Sum.map_inl] at hi
    exact Sum.inl.inj (finSumFinEquiv.injective hi)
  · apply Equiv.ext
    intro i
    have hi := congrArg (fun σ : Equiv.Perm (Fin (q+r)) =>
      σ (finSumFinEquiv (Sum.inr i))) h
    simp only [splitPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply,
      Equiv.sumCongr_apply, Sum.map_inr] at hi
    exact Sum.inr.inj (finSumFinEquiv.injective hi)

@[expose] noncomputable def standardCutPermEquiv {q r : ℕ} :
    Equiv.Perm (Fin q) × Equiv.Perm (Fin r) ≃ CutPerm (@suffixSlot q r) (@suffixSlot q r) :=
  Equiv.ofBijective (fun στ => ⟨splitPerm στ.1 στ.2, splitPerm_suffix_iff στ.1 στ.2⟩) (by
    have hi : Function.Injective (fun στ : Equiv.Perm (Fin q) × Equiv.Perm (Fin r) =>
        (⟨splitPerm στ.1 στ.2, splitPerm_suffix_iff στ.1 στ.2⟩ :
          CutPerm (@suffixSlot q r) (@suffixSlot q r))) :=
      fun _ _ h => splitPerm_injective (congrArg Subtype.val h)
    refine ⟨hi, (Fintype.bijective_iff_injective_and_card _).mpr ⟨hi, ?_⟩ |>.2⟩
    rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm,
      Fintype.card_fin, Fintype.card_fin, standardCut_card, mul_comm])

omit [Fintype ι] [DecidableEq ι] in
theorem appendWord_splitPerm {q r : ℕ} (v : Fin q → ι) (w : Fin r → ι)
    (σ : Equiv.Perm (Fin q)) (τ : Equiv.Perm (Fin r)) :
    appendWord v w ∘ splitPerm σ τ = appendWord (v ∘ σ) (w ∘ τ) := by
  funext i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
  cases j <;> simp [splitPerm, appendWord, Equiv.permCongr_apply]

omit [Fintype ι] [DecidableEq ι] in
theorem appendTensor_appendWord {q r : ℕ}
    (B : (Fin q → ι) → ℝ) (C : (Fin r → ι) → ℝ) (v : Fin q → ι) (w : Fin r → ι) :
    appendTensor B C (appendWord v w) = B v * C w := by
  unfold appendTensor
  have h : appendWordEquiv (v,w) = appendWord v w := rfl
  rw [← h, Equiv.symm_apply_apply]

omit [DecidableEq ι] in
theorem full_inner_permuted {r : ℕ} {A : (Fin r → ι) → ℝ} (hA : Symmetric A)
    (C : (Fin r → ι) → ℝ) (τ : Equiv.Perm (Fin r)) :
    (∑ w, A w * C (w ∘ τ)) = ∑ w, A w * C w := by
  trans ∑ w, A (w ∘ τ) * C (w ∘ τ)
  · exact Finset.sum_congr rfl (fun w _ => by rw [hA w τ])
  · exact sum_wordPerm (fun w => A w * C w) τ

theorem chaos_precompose_perm {q : ℕ} (B : (Fin q → ι) → ℝ) (σ : Equiv.Perm (Fin q))
    (x : ι → ℝ) :
    chaos (fun v => B (v ∘ σ)) x = chaos B x := by
  unfold chaos
  trans ∑ v, B (v ∘ σ) * raw (multiplicity (v ∘ σ)) x
  · exact Finset.sum_congr rfl (fun v _ => by rw [multiplicity_comp])
  · exact sum_wordPerm (fun v => B v * raw (multiplicity v) x) σ

@[expose] noncomputable def designatedWholeTerm {q r : ℕ}
    (A : (Fin r → ι) → ℝ) (B : (Fin q → ι) → ℝ) (C : (Fin r → ι) → ℝ)
    (σ : Equiv.Perm (Fin q)) (τ : Equiv.Perm (Fin r)) (x : ι → ℝ) : ℝ :=
  chaos (fun v => ∑ w, A w * appendTensor B C (appendWord v w ∘ splitPerm σ τ)) x

theorem designatedWholeTerm_eq {q r : ℕ}
    {A : (Fin r → ι) → ℝ} (hA : Symmetric A) (B : (Fin q → ι) → ℝ) (C : (Fin r → ι) → ℝ)
    (σ : Equiv.Perm (Fin q)) (τ : Equiv.Perm (Fin r)) (x : ι → ℝ) :
    designatedWholeTerm A B C σ τ x = (∑ w, A w * C w) * chaos B x := by
  have ht (v : Fin q → ι) :
      (∑ w, A w * appendTensor B C (appendWord v w ∘ splitPerm σ τ)) =
        B (v ∘ σ) * ∑ w, A w * C w := by
    simp_rw [appendWord_splitPerm,appendTensor_appendWord]
    rw [← full_inner_permuted hA C τ, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  unfold designatedWholeTerm
  simp_rw [ht]
  rw [← chaos_precompose_perm B σ x]
  unfold chaos
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem designated_whole_block_contribution {q r : ℕ}
    {A : (Fin r → ι) → ℝ} (hA : Symmetric A) (B : (Fin q → ι) → ℝ) (C : (Fin r → ι) → ℝ)
    (x : ι → ℝ) :
    slotFactor 0 q r *
      (∑ σ : Equiv.Perm (Fin q), ∑ τ : Equiv.Perm (Fin r), designatedWholeTerm A B C σ τ x) /
        ((q+r).factorial : ℝ) =
      ((r.factorial : ℝ) * ∑ w, A w * C w) * chaos B x := by
  simp_rw [designatedWholeTerm_eq hA B C]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hf := whole_block_factor (q := q) (r := r)
  calc
    _ = (slotFactor 0 q r * ((r.factorial : ℝ) * (q.factorial : ℝ)) / ((q+r).factorial : ℝ)) *
         ((∑ w, A w * C w) * chaos B x) := by ring
    _ = _ := by rw [hf]; ring
theorem designated_whole_block_actual_cut {q r : ℕ}
    {A : (Fin r → ι) → ℝ} (hA : Symmetric A) (B : (Fin q → ι) → ℝ) (C : (Fin r → ι) → ℝ)
    (x : ι → ℝ) :
    slotFactor 0 q r *
      (∑ σ : CutPerm (@suffixSlot q r) (@suffixSlot q r),
        chaos (fun v => ∑ w, A w * appendTensor B C (appendWord v w ∘ σ.val)) x) /
        ((q+r).factorial : ℝ) =
      ((r.factorial : ℝ) * ∑ w, A w * C w) * chaos B x := by
  rw [← designated_whole_block_contribution hA B C x, ← Fintype.sum_prod_type']
  congr 2
  apply Fintype.sum_equiv (standardCutPermEquiv (q := q) (r := r)).symm
  intro σ
  obtain ⟨⟨π,τ⟩,rfl⟩ := (standardCutPermEquiv (q := q) (r := r)).surjective σ
  rw [Equiv.symm_apply_apply]
  rfl

@[expose] def relocatedCutEquiv {q r : ℕ} (π : Equiv.Perm (Fin (q+r))) :
    CutPerm (@suffixSlot q r) (@suffixSlot q r) ≃
      CutPerm (fun i => suffixSlot (q := q) (r := r) (π i)) (@suffixSlot q r) where
  toFun g := ⟨g.val * π, fun i => g.property (π i)⟩
  invFun g := ⟨g.val * π.symm, by
    intro i
    simpa only [Equiv.apply_symm_apply, Equiv.Perm.mul_apply] using g.property (π.symm i)⟩
  left_inv g := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    simp [Equiv.Perm.mul_apply]
  right_inv g := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    simp [Equiv.Perm.mul_apply]

theorem relocated_whole_block_actual_cut {q r : ℕ}
    {A : (Fin r → ι) → ℝ} (hA : Symmetric A) (B : (Fin q → ι) → ℝ) (C : (Fin r → ι) → ℝ)
    (T : (Fin (q+r) → ι) → ℝ) (π : Equiv.Perm (Fin (q+r)))
    (hT : ∀ v, T (v ∘ π) = appendTensor B C v) (x : ι → ℝ) :
    slotFactor 0 q r *
      (∑ σ : CutPerm (fun i => suffixSlot (q := q) (r := r) (π i)) (@suffixSlot q r),
        chaos (fun v => ∑ w, A w * T (appendWord v w ∘ σ.val)) x) /
        ((q+r).factorial : ℝ) =
      ((r.factorial : ℝ) * ∑ w, A w * C w) * chaos B x := by
  rw [← designated_whole_block_actual_cut hA B C x]
  congr 2
  apply Fintype.sum_equiv (relocatedCutEquiv π).symm
  intro σ
  obtain ⟨τ,rfl⟩ := (relocatedCutEquiv π).surjective σ
  rw [Equiv.symm_apply_apply]
  have h (v : Fin q → ι) (w : Fin r → ι) :
      T (appendWord v w ∘ (relocatedCutEquiv π τ).val) =
      appendTensor B C (appendWord v w ∘ τ.val) := by
    change T ((appendWord v w ∘ τ.val) ∘ π) = _
    exact hT _
  simp_rw [h]
end Whole

#print axioms relocated_whole_block_actual_cut
#print axioms designated_whole_block_contribution
#print axioms cutPermEquiv
#print axioms card_cutPerm
#print axioms whole_block_factor
end Green17.SymmetricChaos
