module
public import Green17.WholeBlockContraction
public import Green17.KroneckerOpNorm

public section
open MeasureTheory Filter Matrix
open scoped BigOperators Matrix.Norms.L2Operator Topology
namespace Green17.SymmetricChaos
open HermiteProduct
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem transportArray_apply_word {d e : ℕ} (h : d = e) (T : (Fin d → ι) → ℝ)
    (v : Fin e → ι) : transportArray h T v = T (transportWord h.symm v) := by
  subst e
  rfl

theorem chaos_transport {d e : ℕ} (h : d = e) (T : (Fin d → ι) → ℝ) (x : ι → ℝ) :
    chaos (transportArray h T) x = chaos T x := by subst e; rfl

@[expose] noncomputable def fullFixed {q r : ℕ}
    (A : (Fin r → ι) → ℝ) (T : (Fin (q+r) → ι) → ℝ) (σ : Equiv.Perm (Fin (q+r)))
    (v : Fin q → ι) : ℝ :=
  ∑ w : Fin r → ι, A w * T (appendWord v w ∘ σ)

@[expose] noncomputable def fullUnpermuted {q r : ℕ}
    (A : (Fin r → ι) → ℝ) (T : (Fin (q+r) → ι) → ℝ) (v : Fin q → ι) : ℝ :=
  ∑ w : Fin r → ι, A w * T (appendWord v w)

omit [DecidableEq ι] in
theorem contract_full_left {q r : ℕ}
    (A : (Fin r → ι) → ℝ) (T : (Fin (q+r) → ι) → ℝ) :
    contract (p := 0) (q := q) (r := r) (transportArray (Nat.zero_add r).symm A) T =
      transportArray (Nat.zero_add q).symm (fullUnpermuted A T) := by
  funext z
  unfold contract fullUnpermuted
  rw [transportArray_apply_word]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [appendWord_empty_left, transportArray_cancel]
  have hz : ((appendWordEquiv (ι := ι) (d := 0) (e := q)).symm z).2 =
      transportWord (Nat.zero_add q) z := by
    funext i
    change z (finSumFinEquiv (Sum.inr i)) = z (Fin.cast (Nat.zero_add q).symm i)
    rw [finSumFinEquiv_apply_right]
    congr 1
    exact Fin.ext (Nat.zero_add _)
  rw [hz]

omit [DecidableEq ι] in
theorem fullUnpermuted_symmetrize {q r : ℕ}
    (A : (Fin r → ι) → ℝ) (T : (Fin (q+r) → ι) → ℝ) (v : Fin q → ι) :
    fullUnpermuted A (symmetrize T) v =
      ((q+r).factorial : ℝ)⁻¹ * ∑ σ, fullFixed A T σ v := by
  unfold fullUnpermuted fullFixed symmetrize
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun σ _ => ?_))
  ring

theorem chaos_fullUnpermuted_symmetrize {q r : ℕ}
    (A : (Fin r → ι) → ℝ) (T : (Fin (q+r) → ι) → ℝ) (x : ι → ℝ) :
    chaos (fullUnpermuted A (symmetrize T)) x =
      ((q+r).factorial : ℝ)⁻¹ * ∑ σ, chaos (fullFixed A T σ) x := by
  unfold chaos
  simp_rw [fullUnpermuted_symmetrize]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun v _ => ?_))
  ring

@[expose] def fullLeftOrder (q r : ℕ) : Fin (min r (q+r)+1) :=
  ⟨r, Nat.lt_succ_iff.mpr (le_min le_rfl (Nat.le_add_left ..))⟩

theorem blockAt_fullLeft_symmetrize {q r : ℕ}
    {A : (Fin r → ι) → ℝ} (hA : Symmetric A) (T : (Fin (q+r) → ι) → ℝ) (x : ι → ℝ) :
    blockAt A (symmetrize T) x (fullLeftOrder q r) =
      slotFactor 0 q r * (∑ σ, chaos (fullFixed A T σ) x) / ((q+r).factorial : ℝ) := by
  rw [blockAt_eq_contract (p := 0) (q := q) (fullLeftOrder q r)
    (Nat.zero_add r).symm rfl hA (symmetric_symmetrize T)]
  change slotFactor 0 q r * chaos (contract (transportArray (Nat.zero_add r).symm A)
    (symmetrize T)) x = _
  rw [contract_full_left, chaos_transport, chaos_fullUnpermuted_symmetrize]
  rw [div_eq_mul_inv]
  ring

theorem wordNorm_fullFixed_le {q r : ℕ}
    (A : (Fin r → ι) → ℝ) (T : (Fin (q+r) → ι) → ℝ)
    (σ : Equiv.Perm (Fin (q+r))) :
    wordNorm (fullFixed A T σ) ≤ ‖flatten (fun u => T (u ∘ σ))‖ * wordNorm A := by
  have h := Green17.Flattening.sum_mulVec_sq_le (flatten (p := q) (r := r) (fun u => T (u ∘ σ))) A
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0)
    (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
  rw [wordNorm_sq,mul_pow]
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  convert h using 2
  unfold fullFixed Matrix.mulVec dotProduct flatten
  congr 1
  exact Finset.sum_congr rfl (fun w _ => mul_comm _ _)

theorem tendsto_fullFixed_of_split_op {S : Type*} {l : Filter S} {ι : S → Type*}
    [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)] {q r : ℕ}
    {A : (s : S) → (Fin r → ι s) → ℝ} {T : (s : S) → (Fin (q+r) → ι s) → ℝ}
    {C : ℝ} (ha : ∀ᶠ s in l, wordNorm (A s) ≤ C)
    (σ : Equiv.Perm (Fin (q+r)))
    (hop : Tendsto (fun s => ‖flatten (fun u => T s (u ∘ σ))‖) l (𝓝 0)) :
    Tendsto (fun s => ‖chaosL2 (fullFixed (A s) (T s) σ)‖) l (𝓝 0) := by
  have h := (hop.const_mul (Real.sqrt (q.factorial : ℝ))).mul (tendsto_const_nhds (x := C))
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa only [mul_zero,zero_mul] using h)
  filter_upwards [ha] with s hs
  apply (norm_chaosL2_le _).trans
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((wordNorm_fullFixed_le _ _ _).trans
    (mul_le_mul_of_nonneg_left hs (norm_nonneg _))) (Real.sqrt_nonneg _)

theorem tendsto_partial_old_permutations {S : Type*} {l : Filter S} {ι : S → Type*}
    [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)] {q r : ℕ}
    {A : (s : S) → (Fin r → ι s) → ℝ} {T : (s : S) → (Fin (q+r) → ι s) → ℝ}
    {C : ℝ} (ha : ∀ᶠ s in l, wordNorm (A s) ≤ C)
    (P : Finset (Equiv.Perm (Fin (q+r))))
    (hop : ∀ σ ∈ P, Tendsto (fun s => ‖flatten (fun u => T s (u ∘ σ))‖) l (𝓝 0)) :
    Tendsto (fun s => ‖∑ σ ∈ P, chaosL2 (fullFixed (A s) (T s) σ)‖) l (𝓝 0) := by
  have h : Tendsto (fun s => ∑ σ ∈ P, ‖chaosL2 (fullFixed (A s) (T s) σ)‖) l (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum P
      (fun σ hσ => tendsto_fullFixed_of_split_op ha σ (hop σ hσ))
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (Filter.Eventually.of_forall fun s => norm_sum_le P _) h

#print axioms tendsto_partial_old_permutations
#print axioms blockAt_fullLeft_symmetrize
end Green17.SymmetricChaos
