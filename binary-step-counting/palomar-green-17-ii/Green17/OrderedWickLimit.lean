module
public import Green17.OrderedWickProduct
public import Green17.WickBlockL2

public section
open MeasureTheory Filter Matrix
open scoped BigOperators Matrix.Norms.L2Operator Topology
namespace Green17.SymmetricChaos
open HermiteProduct
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem hsNorm_flatten {p r : ℕ} (A : (Fin (p+r) → ι) → ℝ) :
    Green17.Flattening.hsNorm (flatten (p := p) (r := r) A) = wordNorm A := by
  unfold Green17.Flattening.hsNorm wordNorm
  congr 1
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (appendWordEquiv (ι := ι) (d := p) (e := r))
  intro z
  rfl

omit [DecidableEq ι] in
theorem wordNorm_transport {d e : ℕ} (h : d = e) (A : (Fin d → ι) → ℝ) :
    wordNorm (transportArray h A) = wordNorm A := by subst e; rfl

@[expose] noncomputable def productTermL2 {d e : ℕ}
    (A : (Fin d → ι) → ℝ) (B : (Fin e → ι) → ℝ) (r : Fin (min d e+1)) :
    (ι → ℝ) →₂[std ι] ℝ :=
  wickBlockL2 (transportArray (leftSize r) A) (transportArray (rightSize r) B)

theorem productTermL2_ae {d e : ℕ} {A : (Fin d → ι) → ℝ} {B : (Fin e → ι) → ℝ}
    (hA : Symmetric A) (hB : Symmetric B) (r : Fin (min d e+1)) :
    ((productTermL2 A B r : (ι → ℝ) →₂[std ι] ℝ) : (ι → ℝ) → ℝ)
      =ᵐ[std ι] fun x => blockAt A B x r := by
  refine (wickBlockL2_ae_eq (symmetric_transport (leftSize r) hA)
    (symmetric_transport (rightSize r) hB)).trans (Filter.Eventually.of_forall fun x => ?_)
  change _ = blockAt A B x r
  rw [wickBlock_eq_slotFactor_contract (symmetric_transport (leftSize r) hA)
    (symmetric_transport (rightSize r) hB), blockAt_eq_contract r (leftSize r) (rightSize r) hA hB]

theorem productL2_ae {d e : ℕ} {A : (Fin d → ι) → ℝ} {B : (Fin e → ι) → ℝ}
    (hA : Symmetric A) (hB : Symmetric B) :
    ((∑ r, productTermL2 A B r : (ι → ℝ) →₂[std ι] ℝ) : (ι → ℝ) → ℝ)
      =ᵐ[std ι] fun x => chaos A x * chaos B x := by
  refine (Lp.coeFn_finsetSum Finset.univ _).trans ((eventuallyEq_sum
    (fun r _ => productTermL2_ae hA hB r)).trans ?_)
  exact Filter.Eventually.of_forall (fun x => by
    rw [Finset.sum_apply]
    exact (chaos_mul_sum_blockAt A B x).symm)

theorem tendsto_proper_sum {S : Type*} {l : Filter S} {ι : S → Type*}
    [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)] {d e : ℕ}
    {A : (s : S) → (Fin d → ι s) → ℝ} {B : (s : S) → (Fin e → ι s) → ℝ}
    {CA CB : ℝ} (ha : ∀ᶠ s in l, wordNorm (A s) ≤ CA) (hb : ∀ᶠ s in l, wordNorm (B s) ≤ CB)
    (P : Finset (Fin (min d e+1)))
    (hop : ∀ r ∈ P,
      Tendsto (fun s => ‖flatten (transportArray (leftSize r) (A s))‖) l (𝓝 0) ∨
      Tendsto (fun s => ‖flatten (transportArray (rightSize r) (B s))‖) l (𝓝 0)) :
    Tendsto (fun s => ‖∑ r ∈ P, productTermL2 (A s) (B s) r‖) l (𝓝 0) := by
  have hterm : ∀ r ∈ P, Tendsto (fun s => ‖productTermL2 (A s) (B s) r‖) l (𝓝 0) := by
    intro r hr
    rcases hop r hr with h | h
    · exact tendsto_norm_wickBlock h (by simpa only [hsNorm_flatten, wordNorm_transport] using hb)
    · exact tendsto_norm_wickBlock_right
        (by simpa only [hsNorm_flatten, wordNorm_transport] using ha) h
  have hsum : Tendsto (fun s => ∑ r ∈ P, ‖productTermL2 (A s) (B s) r‖) l (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum P hterm
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (Filter.Eventually.of_forall fun s => norm_sum_le P (fun r => productTermL2 (A s) (B s) r)) hsum

theorem tendsto_product_minus_survivors {S : Type*} {l : Filter S} {ι : S → Type*}
    [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)] {d e : ℕ}
    {A : (s : S) → (Fin d → ι s) → ℝ} {B : (s : S) → (Fin e → ι s) → ℝ}
    {CA CB : ℝ} (ha : ∀ᶠ s in l, wordNorm (A s) ≤ CA) (hb : ∀ᶠ s in l, wordNorm (B s) ≤ CB)
    (P : Finset (Fin (min d e+1)))
    (hop : ∀ r ∈ P,
      Tendsto (fun s => ‖flatten (transportArray (leftSize r) (A s))‖) l (𝓝 0) ∨
      Tendsto (fun s => ‖flatten (transportArray (rightSize r) (B s))‖) l (𝓝 0)) :
    Tendsto (fun s => ‖(∑ r, productTermL2 (A s) (B s) r) -
      ∑ r ∈ Finset.univ \ P, productTermL2 (A s) (B s) r‖) l (𝓝 0) := by
  have h (s : S) : (∑ r, productTermL2 (A s) (B s) r) -
      ∑ r ∈ Finset.univ \ P, productTermL2 (A s) (B s) r =
      ∑ r ∈ P, productTermL2 (A s) (B s) r := by
    rw [← Finset.sum_sdiff (Finset.subset_univ P)]
    abel
  simp_rw [h]
  exact tendsto_proper_sum ha hb P hop

#print axioms tendsto_product_minus_survivors
#print axioms productL2_ae
#print axioms tendsto_proper_sum
end Green17.SymmetricChaos
