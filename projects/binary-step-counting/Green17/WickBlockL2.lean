module
public import Green17.OrderedWickBlock
public import Green17.FlatteningContraction
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

public section
open MeasureTheory Filter WithLp Matrix
open scoped BigOperators RealInnerProductSpace Matrix.Norms.L2Operator Topology
namespace Green17.SymmetricChaos
open HermiteProduct
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}

@[expose] noncomputable def wordNorm (T : (Fin d → ι) → ℝ) : ℝ :=
  Real.sqrt (∑ u, T u ^ 2)

omit [DecidableEq ι] in
theorem wordNorm_sq (T : (Fin d → ι) → ℝ) : wordNorm T ^ 2 = ∑ u, T u ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem integral_chaos_sq_le (T : (Fin d → ι) → ℝ) :
    (∫ x, chaos T x * chaos T x ∂std ι) ≤ (d.factorial : ℝ) * wordNorm T ^ 2 := by
  rw [integral_chaos_mul_coefficients, wordNorm_sq, sum_profile, Finset.mul_sum]
  refine Finset.sum_le_sum (fun a _ => ?_)
  have ha : amplitude T a ^ 2 ≤ (copies a : ℝ) *
      ∑ u : {u // profile u = a}, T u.val ^ 2 := by
    have hh := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      (Finset.univ : Finset {u // profile u = a})
      (r := fun u => T u.val) (f := fun _ => (1:ℝ)) (g := fun u => T u.val ^ 2)
      (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _) (fun _ _ => by simp)
    simpa [amplitude,copies] using hh
  have hw := factorialWeight_pos a.val
  calc
    coefficient T a * coefficient T a
      = amplitude T a ^ 2 * factorialWeight a.val := by
        have h := Real.sq_sqrt hw.le
        calc
          _ = amplitude T a ^ 2 * (Real.sqrt (factorialWeight a.val))^2 := by
            simp only [coefficient]; ring
          _ = _ := by rw [h]
    _ ≤ ((copies a : ℝ) * ∑ u : {u // profile u = a}, T u.val ^ 2) *
        factorialWeight a.val := mul_le_mul_of_nonneg_right ha hw.le
    _ = _ := by rw [← copies_factorial a]; ring

theorem continuous_chaos (T : (Fin d → ι) → ℝ) : Continuous (chaos T) := by
  have h : Continuous (fun x => ∑ a : Multi ι d, amplitude T a * raw a.val x) :=
    continuous_finsetSum _ (fun a _ => continuous_const.mul (continuous_raw a.val))
  convert h using 1
  exact funext (chaos_grouped T)

theorem memLp_chaos (T : (Fin d → ι) → ℝ) : MemLp (chaos T) 2 (std ι) := by
  rw [memLp_two_iff_integrable_sq (continuous_chaos T).aestronglyMeasurable]
  simpa only [pow_two] using integrable_chaos_mul T T

@[expose] noncomputable def chaosL2 (T : (Fin d → ι) → ℝ) : (ι → ℝ) →₂[std ι] ℝ :=
  (memLp_chaos T).toLp (chaos T)

theorem norm_chaosL2_sq (T : (Fin d → ι) → ℝ) :
    ‖chaosL2 T‖ ^ 2 = ∫ x, chaos T x * chaos T x ∂std ι := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_chaos T).coeFn_toLp] with x hx
  rw [chaosL2, hx]
  rfl

theorem norm_chaosL2_le (T : (Fin d → ι) → ℝ) :
    ‖chaosL2 T‖ ≤ Real.sqrt (d.factorial : ℝ) * wordNorm T := by
  have hd : 0 ≤ (d.factorial : ℝ) := by positivity
  have h₁ : 0 ≤ Real.sqrt (d.factorial : ℝ) * wordNorm T :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h₂ : ‖chaosL2 T‖ ^ 2 ≤ (Real.sqrt (d.factorial : ℝ) * wordNorm T)^2 := by
    rw [norm_chaosL2_sq, mul_pow, Real.sq_sqrt hd]
    exact integral_chaos_sq_le T
  nlinarith [norm_nonneg (chaosL2 T)]

@[expose] def flatten {p r : ℕ} (A : (Fin (p+r) → ι) → ℝ) :
    Matrix (Fin p → ι) (Fin r → ι) ℝ :=
  fun u w => A (appendWord u w)

omit [DecidableEq ι] in
theorem wordNorm_contract {p q r : ℕ}
    (A : (Fin (p+r) → ι) → ℝ) (B : (Fin (q+r) → ι) → ℝ) :
    wordNorm (contract A B) = Green17.Flattening.hsNorm (flatten A * (flatten B)ᵀ) := by
  unfold wordNorm Green17.Flattening.hsNorm
  congr 1
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (appendWordEquiv (ι := ι) (d := p) (e := q)).symm
  intro z
  rfl

theorem norm_chaos_contract_le {p q r : ℕ}
    (A : (Fin (p+r) → ι) → ℝ) (B : (Fin (q+r) → ι) → ℝ) :
    ‖chaosL2 (contract A B)‖ ≤ Real.sqrt ((p+q).factorial : ℝ) *
      (‖flatten A‖ * Green17.Flattening.hsNorm (flatten B)) := by
  apply (norm_chaosL2_le _).trans
  rw [wordNorm_contract]
  exact mul_le_mul_of_nonneg_left (Green17.Flattening.hsNorm_contraction_le _ _) (Real.sqrt_nonneg _)

theorem tendsto_norm_chaos_contract {S : Type*} {l : Filter S} {ι : S → Type*}
    [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)] {p q r : ℕ}
    {A : (s : S) → (Fin (p+r) → ι s) → ℝ} {B : (s : S) → (Fin (q+r) → ι s) → ℝ}
    {C : ℝ} (ha : Tendsto (fun s => ‖flatten (A s)‖) l (𝓝 0))
    (hb : ∀ᶠ s in l, Green17.Flattening.hsNorm (flatten (B s)) ≤ C) :
    Tendsto (fun s => ‖chaosL2 (contract (A s) (B s))‖) l (𝓝 0) := by
  have h := Green17.Flattening.tendsto_contraction_of_bound ha hb
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa only [mul_zero] using h.const_mul (Real.sqrt ((p+q).factorial : ℝ)))
  exact Filter.Eventually.of_forall (fun s => by
    simpa only [wordNorm_contract] using norm_chaosL2_le (contract (A s) (B s)))

@[expose] noncomputable def wickBlockL2 {p q r : ℕ}
    (A : (Fin (p+r) → ι) → ℝ) (B : (Fin (q+r) → ι) → ℝ) : (ι → ℝ) →₂[std ι] ℝ :=
  slotFactor p q r • chaosL2 (contract A B)

theorem wickBlockL2_ae_eq {p q r : ℕ}
    {A : (Fin (p+r) → ι) → ℝ} {B : (Fin (q+r) → ι) → ℝ}
    (hA : Symmetric A) (hB : Symmetric B) :
    (wickBlockL2 A B : (ι → ℝ) → ℝ) =ᵐ[std ι] wickBlock A B := by
  have hp := (memLp_chaos (contract A B)).coeFn_toLp
  unfold wickBlockL2
  filter_upwards [Lp.coeFn_smul (slotFactor p q r) (chaosL2 (contract A B)), hp] with x h₁ h₂
  rw [h₁, Pi.smul_apply, smul_eq_mul, chaosL2, h₂, wickBlock_eq_slotFactor_contract hA hB]

theorem tendsto_norm_wickBlock {S : Type*} {l : Filter S} {ι : S → Type*}
    [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)] {p q r : ℕ}
    {A : (s : S) → (Fin (p+r) → ι s) → ℝ} {B : (s : S) → (Fin (q+r) → ι s) → ℝ}
    {C : ℝ} (ha : Tendsto (fun s => ‖flatten (A s)‖) l (𝓝 0))
    (hb : ∀ᶠ s in l, Green17.Flattening.hsNorm (flatten (B s)) ≤ C) :
    Tendsto (fun s => ‖wickBlockL2 (A s) (B s)‖) l (𝓝 0) := by
  simp only [wickBlockL2, norm_smul]
  simpa only [mul_zero] using (tendsto_norm_chaos_contract ha hb).const_mul ‖slotFactor p q r‖

theorem hsNorm_transpose_real {I J : Type*} [Fintype I] [Fintype J] (A : Matrix I J ℝ) :
    Green17.Flattening.hsNorm Aᵀ = Green17.Flattening.hsNorm A := by
  unfold Green17.Flattening.hsNorm
  congr 1
  simp only [Matrix.transpose_apply]
  exact Finset.sum_comm

omit [DecidableEq ι] in
theorem wordNorm_contract_swap {p q r : ℕ}
    (A : (Fin (p+r) → ι) → ℝ) (B : (Fin (q+r) → ι) → ℝ) :
    wordNorm (contract A B) = wordNorm (contract B A) := by
  rw [wordNorm_contract, wordNorm_contract, ← hsNorm_transpose_real (flatten A * (flatten B)ᵀ),
    Matrix.transpose_mul, Matrix.transpose_transpose]

theorem tendsto_norm_wickBlock_right {S : Type*} {l : Filter S} {ι : S → Type*}
    [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)] {p q r : ℕ}
    {A : (s : S) → (Fin (p+r) → ι s) → ℝ} {B : (s : S) → (Fin (q+r) → ι s) → ℝ}
    {C : ℝ} (ha : ∀ᶠ s in l, Green17.Flattening.hsNorm (flatten (A s)) ≤ C)
    (hb : Tendsto (fun s => ‖flatten (B s)‖) l (𝓝 0)) :
    Tendsto (fun s => ‖wickBlockL2 (A s) (B s)‖) l (𝓝 0) := by
  have ht := Green17.Flattening.tendsto_contraction_of_bound hb ha
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa only [mul_zero] using ht.const_mul (‖slotFactor p q r‖ * Real.sqrt ((p+q).factorial : ℝ)))
  exact Filter.Eventually.of_forall (fun s => by
    rw [wickBlockL2, norm_smul]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [← wordNorm_contract (B s) (A s), ← wordNorm_contract_swap (A s) (B s)]
    exact norm_chaosL2_le _)

#print axioms tendsto_norm_wickBlock_right
#print axioms tendsto_norm_wickBlock
#print axioms wickBlockL2_ae_eq
#print axioms norm_chaos_contract_le
#print axioms tendsto_norm_chaos_contract
end Green17.SymmetricChaos
