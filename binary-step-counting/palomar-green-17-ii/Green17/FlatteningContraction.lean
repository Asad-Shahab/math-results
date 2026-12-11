module
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Tactic.Linarith

public section
open scoped BigOperators Topology
open Matrix Filter WithLp
namespace Green17.Flattening
variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

@[expose] noncomputable def hsNorm (A : Matrix I J ℝ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, A i j ^ 2)

theorem hsNorm_nonneg (A : Matrix I J ℝ) : 0 ≤ hsNorm A := Real.sqrt_nonneg _

theorem hsNorm_sq (A : Matrix I J ℝ) : hsNorm A ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

section
open scoped Matrix.Norms.Frobenius in
theorem hsNorm_eq_frobenius (A : Matrix I J ℝ) : hsNorm A = ‖A‖ := by
  simp only [hsNorm, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow,
    Real.rpow_two, Real.norm_eq_abs, sq_abs]
end

open scoped Matrix.Norms.L2Operator

theorem hsNorm_contraction_le [DecidableEq J] (A : Matrix I J ℝ) (B : Matrix K J ℝ) :
    hsNorm (A * Bᵀ) ≤ ‖A‖ * hsNorm B := by
  have hvec (k : K) :
      ‖toLp 2 (fun i : I => (A * Bᵀ) i k)‖ ≤ ‖A‖ * ‖toLp 2 (fun j : J => B k j)‖ := by
    have hv : (fun i : I => (A * Bᵀ) i k) = A *ᵥ (fun j : J => B k j) := by
      funext i
      rfl
    rw [hv]
    exact A.l2_opNorm_mulVec (toLp 2 (fun j : J => B k j))
  have hsq (k : K) :
      (∑ i, (A * Bᵀ) i k ^ 2) ≤ ‖A‖ ^ 2 * ∑ j, B k j ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (hvec k) 2
    rw [mul_pow] at h
    simpa only [PiLp.norm_sq_eq_of_L2, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs] using h
  have hs : hsNorm (A * Bᵀ) ^ 2 ≤ (‖A‖ * hsNorm B) ^ 2 := by
    rw [hsNorm_sq, mul_pow, hsNorm_sq, Finset.mul_sum, Finset.sum_comm]
    exact Finset.sum_le_sum (fun k _ => hsq k)
  nlinarith [hsNorm_nonneg (A * Bᵀ), mul_nonneg (norm_nonneg A) (hsNorm_nonneg B)]

theorem tendsto_contraction_of_bound {S : Type*} {l : Filter S}
    {I J K : S → Type*} [∀ s, Fintype (I s)] [∀ s, Fintype (J s)] [∀ s, Fintype (K s)]
    [∀ s, DecidableEq (J s)]
    {A : (s : S) → Matrix (I s) (J s) ℝ} {B : (s : S) → Matrix (K s) (J s) ℝ}
    {C : ℝ} (ha : Tendsto (fun s => ‖A s‖) l (𝓝 0))
    (hb : ∀ᶠ s in l, hsNorm (B s) ≤ C) :
    Tendsto (fun s => hsNorm (A s * (B s)ᵀ)) l (𝓝 0) := by
  refine squeeze_zero' (Filter.Eventually.of_forall fun s => hsNorm_nonneg _) ?_
    (by simpa only [zero_mul] using ha.mul tendsto_const_nhds (b := C))
  filter_upwards [hb] with s hs
  exact (hsNorm_contraction_le (A s) (B s)).trans (mul_le_mul_of_nonneg_left hs (norm_nonneg _))
#print axioms hsNorm_contraction_le
#print axioms tendsto_contraction_of_bound
end Green17.Flattening
