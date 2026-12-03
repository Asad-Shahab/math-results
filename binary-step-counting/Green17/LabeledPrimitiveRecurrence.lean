module
public import Green17.FullLeftMultiblock

public section
open MeasureTheory Filter Matrix
open scoped BigOperators Matrix.Norms.L2Operator Topology
namespace Green17.SymmetricChaos
open HermiteProduct

private theorem sum_filter_partition {X J V : Type*} [Fintype X] [Fintype J] [DecidableEq X]
    [AddCommMonoid V] (p : J → X → Prop) [∀ j, DecidablePred (p j)]
    [DecidablePred (fun x => ∃ j, p j x)]
    (hdis : ∀ {i j : J}, i ≠ j → ∀ x, ¬ (p i x ∧ p j x))
    (f : X → V) :
    (∑ x, f x) = (∑ x ∈ Finset.univ.filter (fun x => ¬ ∃ j, p j x), f x) +
      ∑ j, ∑ x : {x // p j x}, f x.val := by
  let S (j : J) := Finset.univ.filter (p j)
  have hS : (Finset.univ.filter (fun x => ∃ j, p j x)) = Finset.univ.biUnion S := by
    ext x
    simp [S]
  have hD : (↑(Finset.univ : Finset J) : Set J).PairwiseDisjoint S := by
    intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun x hi hj =>
      hdis hij x ⟨(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2⟩
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun x => ∃ j, p j x), hS, Finset.sum_biUnion hD]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simpa only [S, Finset.subtype_univ] using
    (Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (p := p j) f).symm

abbrev WholeCut {q r : ℕ} (π : Equiv.Perm (Fin (q+r))) (σ : Equiv.Perm (Fin (q+r))) :=
  ∀ i, suffixSlot (q := q) (r := r) (π i) ↔ suffixSlot (q := q) (r := r) (σ i)

instance wholeCutDecidable {q r : ℕ} (π : Equiv.Perm (Fin (q+r))) : DecidablePred (WholeCut π) := by
  intro σ
  change Decidable (∀ i, suffixSlot (π i) ↔ suffixSlot (σ i))
  infer_instance

@[expose] def unmatchedPerms {J : Type*} [Fintype J] {q r : ℕ}
    (π : J → Equiv.Perm (Fin (q+r))) : Finset (Equiv.Perm (Fin (q+r))) :=
  Finset.univ.filter (fun σ => ¬ ∃ j, WholeCut (π j) σ)

theorem blockAt_fullLeft_decompose {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] {q r : ℕ}
    {A : (Fin r → ι) → ℝ} (hA : Symmetric A) (T : (Fin (q+r) → ι) → ℝ)
    (π : J → Equiv.Perm (Fin (q+r))) (B : J → (Fin q → ι) → ℝ) (C : J → (Fin r → ι) → ℝ)
    (hdis : ∀ {i j : J}, i ≠ j → ∀ σ, ¬ (WholeCut (π i) σ ∧ WholeCut (π j) σ))
    (hT : ∀ j v, T (v ∘ π j) = appendTensor (B j) (C j) v) (x : ι → ℝ) :
    blockAt A (symmetrize T) x (fullLeftOrder q r) =
      (slotFactor 0 q r / ((q+r).factorial : ℝ)) *
        (∑ σ ∈ unmatchedPerms π, chaos (fullFixed A T σ) x) +
        (∑ j, ((r.factorial : ℝ) * ∑ w, A w * C j w) * chaos (B j) x) := by
  rw [blockAt_fullLeft_symmetrize hA,
    sum_filter_partition (fun j => WholeCut (π j)) hdis (fun σ => chaos (fullFixed A T σ) x)]
  change slotFactor 0 q r * ((∑ σ ∈ unmatchedPerms π, chaos (fullFixed A T σ) x) +
      ∑ j, ∑ σ : CutPerm (fun i => suffixSlot (q := q) (r := r) (π j i)) (@suffixSlot q r),
        chaos (fullFixed A T σ.val) x) / ((q+r).factorial : ℝ) = _
  have h (j : J) :
      (slotFactor 0 q r / ((q+r).factorial : ℝ)) *
        (∑ σ : CutPerm (fun i => suffixSlot (q := q) (r := r) (π j i)) (@suffixSlot q r),
          chaos (fullFixed A T σ.val) x) =
        ((r.factorial : ℝ) * ∑ w, A w * C j w) * chaos (B j) x := by
    rw [div_mul_eq_mul_div]
    exact relocated_whole_block_actual_cut hA (B j) (C j) T (π j) (hT j) x
  calc
    _ = (slotFactor 0 q r / ((q+r).factorial : ℝ)) *
        (∑ σ ∈ unmatchedPerms π, chaos (fullFixed A T σ) x) +
        ∑ j, (slotFactor 0 q r / ((q+r).factorial : ℝ)) *
          (∑ σ : CutPerm (fun i => suffixSlot (q := q) (r := r) (π j i)) (@suffixSlot q r),
            chaos (fullFixed A T σ.val) x) := by rw [← Finset.mul_sum]; ring
    _ = _ := by simp_rw [h]

@[expose] noncomputable def unmatchedContributionL2 {ι J : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype J] {q r : ℕ}
    (A : (Fin r → ι) → ℝ) (T : (Fin (q+r) → ι) → ℝ) (π : J → Equiv.Perm (Fin (q+r))) :
    (ι → ℝ) →₂[std ι] ℝ :=
  (slotFactor 0 q r / ((q+r).factorial : ℝ)) •
    ∑ σ ∈ unmatchedPerms π, chaosL2 (fullFixed A T σ)

@[expose] noncomputable def wholeContributionL2 {ι J : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype J] {q r : ℕ} (A : (Fin r → ι) → ℝ)
    (B : J → (Fin q → ι) → ℝ) (C : J → (Fin r → ι) → ℝ) :
    (ι → ℝ) →₂[std ι] ℝ :=
  ∑ j, ((r.factorial : ℝ) * ∑ w, A w * C j w) • chaosL2 (B j)

private theorem chaosL2_ae {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (A : (Fin d → ι) → ℝ) : (chaosL2 A : (ι → ℝ) → ℝ) =ᵐ[std ι] chaos A :=
  (memLp_chaos A).coeFn_toLp

theorem productTerm_fullLeft_decompose {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] {q r : ℕ}
    {A : (Fin r → ι) → ℝ} (hA : Symmetric A) (T : (Fin (q+r) → ι) → ℝ)
    (π : J → Equiv.Perm (Fin (q+r))) (B : J → (Fin q → ι) → ℝ) (C : J → (Fin r → ι) → ℝ)
    (hdis : ∀ {i j : J}, i ≠ j → ∀ σ, ¬ (WholeCut (π i) σ ∧ WholeCut (π j) σ))
    (hT : ∀ j v, T (v ∘ π j) = appendTensor (B j) (C j) v) :
    productTermL2 A (symmetrize T) (fullLeftOrder q r) =
      unmatchedContributionL2 A T π + wholeContributionL2 A B C := by
  apply Lp.ext
  refine (productTermL2_ae hA (symmetric_symmetrize T) (fullLeftOrder q r)).trans ?_
  refine EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
  unfold unmatchedContributionL2 wholeContributionL2
  have h₁ := (Lp.coeFn_smul (slotFactor 0 q r / ((q+r).factorial : ℝ))
      (∑ σ ∈ unmatchedPerms π, chaosL2 (fullFixed A T σ))).trans
    (((Lp.coeFn_finsetSum _ _).trans
      (eventuallyEq_sum (fun σ _ => chaosL2_ae (fullFixed A T σ)))).const_smul _)
  have h₂ := (Lp.coeFn_finsetSum Finset.univ (fun j =>
    ((r.factorial : ℝ) * ∑ w, A w * C j w) • chaosL2 (B j))).trans
    (eventuallyEq_sum (fun j _ => (Lp.coeFn_smul _ _).trans ((chaosL2_ae (B j)).const_smul _)))
  filter_upwards [h₁,h₂] with x hx₁ hx₂
  rw [Pi.add_apply,hx₁,hx₂,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  exact blockAt_fullLeft_decompose hA T π B C hdis hT x

theorem chaos_appendTensor_symmetrize_right {ι : Type*} [Fintype ι] [DecidableEq ι] {d e : ℕ}
    (A : (Fin d → ι) → ℝ) (T : (Fin e → ι) → ℝ) (x : ι → ℝ) :
    chaos (appendTensor A (symmetrize T)) x = chaos (appendTensor A T) x := by
  have ht (z : Fin (d+e) → ι) :
      appendTensor A (symmetrize T) z = (e.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin e),
        appendTensor A T (z ∘ splitPerm (Equiv.refl _) σ) := by
    obtain ⟨⟨u,v⟩,rfl⟩ := (appendWordEquiv (ι := ι) (d := d) (e := e)).surjective z
    change appendTensor A (symmetrize T) (appendWord u v) =
      (e.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin e),
        appendTensor A T (appendWord u v ∘ splitPerm (Equiv.refl _) σ)
    simp_rw [appendWord_splitPerm,appendTensor_appendWord]
    have hu : u ∘ (Equiv.refl (Fin d) : Equiv.Perm (Fin d)) = u := rfl
    simp only [symmetrize, Finset.mul_sum, hu]
    exact Finset.sum_congr rfl (fun σ _ => by ring)
  unfold chaos
  simp_rw [ht, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h₀ : (e.factorial : ℝ) ≠ 0 := by positivity
  have hs (σ : Equiv.Perm (Fin e)) :
      (∑ z : Fin (d+e) → ι,
        (e.factorial : ℝ)⁻¹ * appendTensor A T (z ∘ splitPerm (Equiv.refl _) σ) * raw (multiplicity z) x) =
        (e.factorial : ℝ)⁻¹ * ∑ z : Fin (d+e) → ι, appendTensor A T z * raw (multiplicity z) x := by
    rw [Finset.mul_sum]
    have h := chaos_precompose_perm (appendTensor A T) (splitPerm (Equiv.refl _) σ) x
    unfold chaos at h
    calc
      _ = (e.factorial : ℝ)⁻¹ *
          ∑ z : Fin (d+e) → ι, appendTensor A T (z ∘ splitPerm (Equiv.refl _) σ) * raw (multiplicity z) x := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ = _ := by rw [h, Finset.mul_sum]
  simp only [hs, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_inv_cancel_left₀ h₀]

theorem chaosL2_appendTensor_symmetrize_right {ι : Type*} [Fintype ι] [DecidableEq ι] {d e : ℕ}
    (A : (Fin d → ι) → ℝ) (T : (Fin e → ι) → ℝ) :
    chaosL2 (appendTensor A (symmetrize T)) = chaosL2 (appendTensor A T) := by
  apply Lp.ext
  have hp : chaos (appendTensor A (symmetrize T)) =ᵐ[std ι] chaos (appendTensor A T) :=
    Filter.Eventually.of_forall (chaos_appendTensor_symmetrize_right A T)
  exact (chaosL2_ae _).trans (hp.trans (chaosL2_ae _).symm)

theorem tendsto_primitive_mul_labeled_top_of_unmatched {S J : Type*} [Fintype J]
    {l : Filter S} {ι : S → Type*} [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)]
    {q d : ℕ} (hd : 0 < d)
    {A : (s : S) → (Fin d → ι s) → ℝ} {T : (s : S) → (Fin (q+d) → ι s) → ℝ}
    (hA : ∀ s, Symmetric (A s)) {CA CT : ℝ}
    (ha : ∀ᶠ s in l, wordNorm (A s) ≤ CA) (ht : ∀ᶠ s in l, wordNorm (T s) ≤ CT)
    (π : J → Equiv.Perm (Fin (q+d)))
    (B : (s : S) → J → (Fin q → ι s) → ℝ) (C : (s : S) → J → (Fin d → ι s) → ℝ)
    (hdis : ∀ {i j : J}, i ≠ j → ∀ σ, ¬ (WholeCut (π i) σ ∧ WholeCut (π j) σ))
    (hT : ∀ s j v, T s (v ∘ π j) = appendTensor (B s j) (C s j) v)
    (hopProper : ∀ r : Fin (min d (q+d)+1), 0 < r.val → r.val < d →
      Tendsto (fun s => ‖flatten (transportArray (leftSize r) (A s))‖) l (𝓝 0))
    (hopPartial : ∀ σ ∈ unmatchedPerms π,
      Tendsto (fun s => ‖chaosL2 (fullFixed (A s) (T s) σ)‖) l (𝓝 0)) :
    Tendsto (fun s => ‖(∑ r, productTermL2 (A s) (symmetrize (T s)) r) -
      (chaosL2 (appendTensor (A s) (T s)) + wholeContributionL2 (A s) (B s) (C s))‖)
      l (𝓝 0) := by
  have htop (s : S) : chaosL2 (appendTensor (A s) (symmetrize (T s))) =
      chaosL2 (appendTensor (A s) (T s)) := chaosL2_appendTensor_symmetrize_right _ _
  simp_rw [← htop]
  let E : Finset (Fin (min d (q+d)+1)) := {0, fullLeftOrder q d}
  let P : Finset (Fin (min d (q+d)+1)) := Finset.univ \ E
  have hP : ∀ r ∈ P, (0 < r.val) ∧ (r.val < d) := by
    intro r hr
    have he := (Finset.mem_sdiff.mp hr).2
    have hr0 : r ≠ 0 := fun h => he (by simp [E,h])
    have hrd : r ≠ fullLeftOrder q d := fun h => he (by simp [E,h])
    have hr0' : r.val ≠ 0 := fun h => hr0 (Fin.ext h)
    have hrd' : r.val ≠ d := fun h => hrd (Fin.ext h)
    have hlt := (Nat.lt_succ_iff.mp r.isLt).trans (min_le_left d (q+d))
    omega
  have hsym : ∀ᶠ s in l, wordNorm (symmetrize (T s)) ≤ CT :=
    ht.mono fun s hs => (wordNorm_symmetrize_le _).trans hs
  have hn := tendsto_product_minus_survivors (A := A) (B := fun s => symmetrize (T s)) ha hsym P
    (fun r hr => Or.inl (hopProper r (hP r hr).1 (hP r hr).2))
  have hE : Finset.univ \ P = E := by ext r; simp [P]
  have hne : (0 : Fin (min d (q+d)+1)) ≠ fullLeftOrder q d := by
    intro h
    have H : 0 = d := congrArg Fin.val h
    omega
  have hEnd (s : S) : (∑ r ∈ Finset.univ \ P, productTermL2 (A s) (symmetrize (T s)) r) =
      chaosL2 (appendTensor (A s) (symmetrize (T s))) +
        productTermL2 (A s) (symmetrize (T s)) (fullLeftOrder q d) := by
    rw [hE]
    change (∑ r ∈ ({0,fullLeftOrder q d} : Finset (Fin (min d (q+d)+1))),
      productTermL2 (A s) (symmetrize (T s)) r) = _
    have hnm : (0 : Fin (min d (q+d)+1)) ∉ ({fullLeftOrder q d} : Finset (Fin (min d (q+d)+1))) := by
      simpa only [Finset.mem_singleton] using hne
    rw [Finset.sum_insert hnm, Finset.sum_singleton, productTerm_zero]
  simp_rw [hEnd] at hn
  have hu : Tendsto (fun s => ‖unmatchedContributionL2 (A s) (T s) π‖) l (𝓝 0) := by
    simp only [unmatchedContributionL2, norm_smul]
    have hsum : Tendsto (fun s => ∑ σ ∈ unmatchedPerms π, ‖chaosL2 (fullFixed (A s) (T s) σ)‖)
        l (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum (unmatchedPerms π) hopPartial
    have h := squeeze_zero' (Filter.Eventually.of_forall fun s => norm_nonneg
      (∑ σ ∈ unmatchedPerms π, chaosL2 (fullFixed (A s) (T s) σ)))
      (Filter.Eventually.of_forall fun s => norm_sum_le (unmatchedPerms π)
        (fun σ => chaosL2 (fullFixed (A s) (T s) σ))) hsum
    simpa only [mul_zero] using h.const_mul ‖(slotFactor 0 q d / ((q+d).factorial : ℝ))‖
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa only [zero_add] using hn.add hu)
  exact Filter.Eventually.of_forall (fun s => by
    have he := productTerm_fullLeft_decompose (hA s) (T s) π (B s) (C s) hdis (hT s)
    have he' : (∑ r, productTermL2 (A s) (symmetrize (T s)) r) -
        (chaosL2 (appendTensor (A s) (symmetrize (T s))) + wholeContributionL2 (A s) (B s) (C s)) =
        ((∑ r, productTermL2 (A s) (symmetrize (T s)) r) -
          (chaosL2 (appendTensor (A s) (symmetrize (T s))) +
            productTermL2 (A s) (symmetrize (T s)) (fullLeftOrder q d))) +
        unmatchedContributionL2 (A s) (T s) π := by rw [he]; abel
    rw [he']
    exact norm_add_le _ _)

theorem tendsto_primitive_mul_labeled_top {S J : Type*} [Fintype J]
    {l : Filter S} {ι : S → Type*} [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)]
    {q d : ℕ} (hd : 0 < d)
    {A : (s : S) → (Fin d → ι s) → ℝ} {T : (s : S) → (Fin (q+d) → ι s) → ℝ}
    (hA : ∀ s, Symmetric (A s)) {CA CT : ℝ}
    (ha : ∀ᶠ s in l, wordNorm (A s) ≤ CA) (ht : ∀ᶠ s in l, wordNorm (T s) ≤ CT)
    (π : J → Equiv.Perm (Fin (q+d)))
    (B : (s : S) → J → (Fin q → ι s) → ℝ) (C : (s : S) → J → (Fin d → ι s) → ℝ)
    (hdis : ∀ {i j : J}, i ≠ j → ∀ σ, ¬ (WholeCut (π i) σ ∧ WholeCut (π j) σ))
    (hT : ∀ s j v, T s (v ∘ π j) = appendTensor (B s j) (C s j) v)
    (hopProper : ∀ r : Fin (min d (q+d)+1), 0 < r.val → r.val < d →
      Tendsto (fun s => ‖flatten (transportArray (leftSize r) (A s))‖) l (𝓝 0))
    (hopPartial : ∀ σ ∈ unmatchedPerms π,
      Tendsto (fun s => ‖flatten (fun u => T s (u ∘ σ))‖) l (𝓝 0)) :
    Tendsto (fun s => ‖(∑ r, productTermL2 (A s) (symmetrize (T s)) r) -
      (chaosL2 (appendTensor (A s) (T s)) + wholeContributionL2 (A s) (B s) (C s))‖)
      l (𝓝 0) :=
  tendsto_primitive_mul_labeled_top_of_unmatched hd hA ha ht π B C hdis hT hopProper
    (fun σ hσ => tendsto_fullFixed_of_split_op ha σ (hopPartial σ hσ))

#print axioms tendsto_primitive_mul_labeled_top
#print axioms productTerm_fullLeft_decompose
#print axioms blockAt_fullLeft_decompose
end Green17.SymmetricChaos
