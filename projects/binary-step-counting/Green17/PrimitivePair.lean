module
public import Green17.OrderedWickLimit

public section
open MeasureTheory Filter Matrix
open scoped BigOperators Matrix.Norms.L2Operator Topology
namespace Green17.SymmetricChaos
open HermiteProduct
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

@[expose] def appendTensor {p q : ℕ} (A : (Fin p → ι) → ℝ) (B : (Fin q → ι) → ℝ)
    (z : Fin (p+q) → ι) : ℝ :=
  A (appendWordEquiv.symm z).1 * B (appendWordEquiv.symm z).2

@[expose] def transportWord {d e : ℕ} (h : d = e) (u : Fin d → ι) : Fin e → ι :=
  fun i => u (Fin.cast h.symm i)

omit [Fintype ι] [DecidableEq ι] in
theorem appendWord_empty_right {p : ℕ} (u : Fin p → ι) (w : Fin 0 → ι) :
    appendWord u w = transportWord (Nat.add_zero p).symm u := by
  funext i
  obtain ⟨j, hj⟩ := finSumFinEquiv.surjective i
  subst i
  cases j with
  | inl j =>
    unfold appendWord transportWord
    rw [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, finSumFinEquiv_apply_left]
    rfl
  | inr j => exact Fin.elim0 j

omit [Fintype ι] [DecidableEq ι] in
theorem appendWord_empty_left {p : ℕ} (u : Fin 0 → ι) (w : Fin p → ι) :
    appendWord u w = transportWord (Nat.zero_add p).symm w := by
  funext i
  obtain ⟨j, hj⟩ := finSumFinEquiv.surjective i
  subst i
  cases j with
  | inr j =>
    unfold appendWord transportWord
    rw [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr, finSumFinEquiv_apply_right]
    congr 1
    exact Fin.ext (Nat.zero_add _).symm
  | inl j => exact Fin.elim0 j

omit [Fintype ι] [DecidableEq ι] in
theorem transportArray_cancel {d e : ℕ} (h : d = e) (A : (Fin d → ι) → ℝ)
    (u : Fin d → ι) :
    transportArray h A (transportWord h u) = A u := by
  subst e
  rfl

omit [DecidableEq ι] in
theorem contract_zero {p q : ℕ} (A : (Fin p → ι) → ℝ) (B : (Fin q → ι) → ℝ) :
    contract (r := 0) (transportArray (Nat.add_zero p).symm A) (transportArray (Nat.add_zero q).symm B) =
      appendTensor A B := by
  funext z
  unfold contract appendTensor
  simp only [appendWord_empty_right, transportArray_cancel]
  simp

theorem productTerm_zero {p q : ℕ} (A : (Fin p → ι) → ℝ) (B : (Fin q → ι) → ℝ) :
    productTermL2 A B 0 = chaosL2 (appendTensor A B) := by
  simp [productTermL2, wickBlockL2, slotFactor, contract_zero]

omit [DecidableEq ι] in
theorem contract_full {d : ℕ} (A B : (Fin d → ι) → ℝ) :
    contract (p := 0) (q := 0) (r := d)
      (transportArray (Nat.zero_add d).symm A) (transportArray (Nat.zero_add d).symm B) =
      fun _ => ∑ w, A w * B w := by
  funext z
  simp only [contract, appendWord_empty_left, transportArray_cancel]

theorem chaos_zero_const (c : ℝ) (x : ι → ℝ) :
    chaos (d := 0) (fun _ : Fin 0 → ι => c) x = c := by
  have h (u : Fin 0 → ι) : multiplicity u = 0 := by
    funext i
    unfold multiplicity
    simp
  unfold chaos
  simp only [h, WickContraction.raw_zero, mul_one]
  simp

theorem chaosL2_zero_const (c : ℝ) :
    (chaosL2 (d := 0) (fun _ : Fin 0 → ι => c) : (ι → ℝ) → ℝ)
      =ᵐ[std ι] fun _ => c := by
  unfold chaosL2
  exact (memLp_chaos _).coeFn_toLp.trans (Filter.Eventually.of_forall (chaos_zero_const c))

@[expose] def lastOrder (d : ℕ) : Fin (min d d+1) := ⟨d, by simp⟩

theorem productTerm_full_ae {d : ℕ} {A B : (Fin d → ι) → ℝ}
    (hA : Symmetric A) (hB : Symmetric B) :
    (productTermL2 A B (lastOrder d) : (ι → ℝ) → ℝ) =ᵐ[std ι]
      fun _ => (d.factorial : ℝ) * ∑ w, A w * B w := by
  refine (productTermL2_ae hA hB (lastOrder d)).trans (Filter.Eventually.of_forall fun x => ?_)
  change blockAt A B x (lastOrder d) = _
  rw [blockAt_eq_contract (p := 0) (q := 0) (lastOrder d)
    (Nat.zero_add d).symm (Nat.zero_add d).symm hA hB]
  change slotFactor 0 0 d * chaos
      (contract (transportArray (Nat.zero_add d).symm A)
        (transportArray (Nat.zero_add d).symm B)) x = _
  rw [contract_full, chaos_zero_const]
  simp [slotFactor]

@[expose] noncomputable def constChaosL2 (c : ℝ) : (ι → ℝ) →₂[std ι] ℝ :=
  chaosL2 (d := 0) (fun _ : Fin 0 → ι => c)

theorem productTerm_full {d : ℕ} {A B : (Fin d → ι) → ℝ}
    (hA : Symmetric A) (hB : Symmetric B) :
    productTermL2 A B (lastOrder d) = constChaosL2 ((d.factorial : ℝ) * ∑ w, A w * B w) := by
  apply Lp.ext
  exact (productTerm_full_ae hA hB).trans (chaosL2_zero_const _).symm

theorem tendsto_primitive_pair_same_degree {S : Type*} {l : Filter S} {ι : S → Type*}
    [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)] {d : ℕ} (hd : 0 < d)
    {A B : (s : S) → (Fin d → ι s) → ℝ}
    (hA : ∀ s, Symmetric (A s)) (hB : ∀ s, Symmetric (B s))
    {CA CB : ℝ} (ha : ∀ᶠ s in l, wordNorm (A s) ≤ CA) (hb : ∀ᶠ s in l, wordNorm (B s) ≤ CB)
    (hop : ∀ r : Fin (min d d+1), 0 < r.val → r.val < d →
      Tendsto (fun s => ‖flatten (transportArray (leftSize r) (A s))‖) l (𝓝 0) ∨
      Tendsto (fun s => ‖flatten (transportArray (rightSize r) (B s))‖) l (𝓝 0)) :
    Tendsto (fun s => ‖(∑ r, productTermL2 (A s) (B s) r) -
      (chaosL2 (appendTensor (A s) (B s)) +
        constChaosL2 ((d.factorial : ℝ) * ∑ w, A s w * B s w))‖) l (𝓝 0) := by
  let E : Finset (Fin (min d d+1)) := {0, lastOrder d}
  let P : Finset (Fin (min d d+1)) := Finset.univ \ E
  have hP : ∀ r ∈ P, (0 < r.val) ∧ (r.val < d) := by
    intro r hr
    have he := (Finset.mem_sdiff.mp hr).2
    have hr0 : r ≠ 0 := fun h => he (by simp [E,h])
    have hrd : r ≠ lastOrder d := fun h => he (by simp [E,h])
    have hr0' : r.val ≠ 0 := fun h => hr0 (Fin.ext h)
    have hrd' : r.val ≠ d := fun h => hrd (Fin.ext h)
    have hlt := r.isLt
    simp only [min_self] at hlt
    omega
  have hT := tendsto_product_minus_survivors ha hb P (fun r hr => hop r (hP r hr).1 (hP r hr).2)
  have hE : Finset.univ \ P = E := by ext r; simp [P]
  have hne : (0 : Fin (min d d+1)) ≠ lastOrder d := by
    intro h
    have H : 0 = d := congrArg Fin.val h
    omega
  have hEnd (s : S) : (∑ r ∈ Finset.univ \ P, productTermL2 (A s) (B s) r) =
      chaosL2 (appendTensor (A s) (B s)) +
        constChaosL2 ((d.factorial : ℝ) * ∑ w, A s w * B s w) := by
    rw [hE]
    change (∑ r ∈ ({0,lastOrder d} : Finset (Fin (min d d+1))), productTermL2 (A s) (B s) r) = _
    have hnm : (0 : Fin (min d d+1)) ∉ ({lastOrder d} : Finset (Fin (min d d+1))) := by
      simpa only [Finset.mem_singleton] using hne
    rw [Finset.sum_insert hnm, Finset.sum_singleton, productTerm_zero, productTerm_full (hA s) (hB s)]
  simp_rw [hEnd] at hT
  exact hT

theorem tendsto_primitive_pair_different_degrees {S : Type*} {l : Filter S} {ι : S → Type*}
    [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)] {d e : ℕ} (hde : d ≠ e)
    {A : (s : S) → (Fin d → ι s) → ℝ} {B : (s : S) → (Fin e → ι s) → ℝ}
    {CA CB : ℝ} (ha : ∀ᶠ s in l, wordNorm (A s) ≤ CA) (hb : ∀ᶠ s in l, wordNorm (B s) ≤ CB)
    (hopA : ∀ r : Fin (min d e+1), 0 < r.val → r.val < d →
      Tendsto (fun s => ‖flatten (transportArray (leftSize r) (A s))‖) l (𝓝 0))
    (hopB : ∀ r : Fin (min d e+1), 0 < r.val → r.val < e →
      Tendsto (fun s => ‖flatten (transportArray (rightSize r) (B s))‖) l (𝓝 0)) :
    Tendsto (fun s => ‖(∑ r, productTermL2 (A s) (B s) r) -
      chaosL2 (appendTensor (A s) (B s))‖) l (𝓝 0) := by
  let P : Finset (Fin (min d e+1)) := Finset.univ.erase 0
  have hP : ∀ r ∈ P, 0 < r.val := by
    intro r hr
    have hr0 : r ≠ 0 := (Finset.mem_erase.mp hr).1
    exact Nat.pos_of_ne_zero (fun h => hr0 (Fin.ext h))
  have hop : ∀ r ∈ P,
      Tendsto (fun s => ‖flatten (transportArray (leftSize r) (A s))‖) l (𝓝 0) ∨
      Tendsto (fun s => ‖flatten (transportArray (rightSize r) (B s))‖) l (𝓝 0) := by
    intro r hr
    have hrb := Nat.lt_succ_iff.mp r.isLt
    have ha := hrb.trans (min_le_left d e)
    have hb := hrb.trans (min_le_right d e)
    by_cases h : r.val < d
    · exact Or.inl (hopA r (hP r hr) h)
    · exact Or.inr (hopB r (hP r hr) (by omega))
  have hT := tendsto_product_minus_survivors ha hb P hop
  have hE : Finset.univ \ P = ({0} : Finset (Fin (min d e+1))) := by
    ext r
    simp [P]
  simpa only [hE, Finset.sum_singleton, productTerm_zero] using hT

#print axioms tendsto_primitive_pair_different_degrees
#print axioms tendsto_primitive_pair_same_degree
#print axioms productTerm_zero
#print axioms productTerm_full_ae
end Green17.SymmetricChaos
