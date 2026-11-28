module
public import Green17.LabeledPrimitiveRecurrence
public import Green17.ChaosMultiplicationBound

public section
open MeasureTheory Filter Matrix WithLp
open scoped BigOperators Matrix.Norms.L2Operator Topology
namespace Green17.Flattening

theorem opNorm_le_of_sq_bound {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℝ) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ x : J → ℝ, (∑ i, (A *ᵥ x) i ^ 2) ≤ C^2 * ∑ j, x j ^ 2) :
    ‖A‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc (fun x => ?_)
  obtain ⟨u,rfl⟩ := (WithLp.equiv 2 (J → ℝ)).symm.surjective x
  change ‖toLp 2 (A *ᵥ u)‖ ≤ C * ‖toLp 2 u‖
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (mul_nonneg hc (norm_nonneg _))
  rw [mul_pow]
  simpa only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs] using h u

@[expose] def reindexMatrix {I J K L : Type*} (a : I ≃ K) (b : J ≃ L) (M : Matrix K L ℝ) :
    Matrix I J ℝ := fun i j => M (a i) (b j)

theorem opNorm_reindex_le {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq J] [DecidableEq L] (a : I ≃ K) (b : J ≃ L) (M : Matrix K L ℝ) :
    ‖reindexMatrix a b M‖ ≤ ‖M‖ := by
  apply opNorm_le_of_sq_bound _ (norm_nonneg _)
  intro x
  let y : L → ℝ := fun l => x (b.symm l)
  have hy (j : J) : y (b j) = x j := by simp [y]
  have hx (i : I) : (reindexMatrix a b M *ᵥ x) i =
      (M *ᵥ y) (a i) := by
    unfold Matrix.mulVec dotProduct reindexMatrix
    exact Fintype.sum_equiv b _ _ (fun j => by rw [hy])
  simp_rw [hx]
  have h := sum_mulVec_sq_le M y
  have h₁ : (∑ i, (M *ᵥ y) (a i) ^ 2) = ∑ k, (M *ᵥ y) k ^ 2 :=
    Fintype.sum_equiv a _ _ (fun _ => rfl)
  have h₂ : (∑ j, x j ^ 2) = ∑ l, y l ^ 2 :=
    Fintype.sum_equiv b _ _ (fun _ => by rw [hy])
  rwa [h₁,h₂]

theorem opNorm_reindex {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq J] [DecidableEq L] (a : I ≃ K) (b : J ≃ L) (M : Matrix K L ℝ) :
    ‖reindexMatrix a b M‖ = ‖M‖ := by
  apply le_antisymm (opNorm_reindex_le a b M)
  have h : reindexMatrix a.symm b.symm (reindexMatrix a b M) = M := by
    ext i j
    simp only [reindexMatrix, Equiv.apply_symm_apply]
  simpa only [h] using (opNorm_reindex_le a.symm b.symm (reindexMatrix a b M))

theorem bilinear_sum_le_opNorm {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (M : Matrix I J ℝ) (a : I → ℝ) (b : J → ℝ) :
    |∑ i, ∑ j, M i j * a i * b j| ≤
      ‖M‖ * Real.sqrt (∑ i, a i^2) * Real.sqrt (∑ j, b j^2) := by
  have he : (∑ i, ∑ j, M i j * a i * b j) = ∑ i, a i * (M *ᵥ b) i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mulVec,dotProduct,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [he]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (M *ᵥ b)
  have hM := sum_mulVec_sq_le M b
  have ha := Finset.sum_nonneg (s := Finset.univ) (fun (i : I) _ => sq_nonneg (a i))
  have hb := Finset.sum_nonneg (s := Finset.univ) (fun (j : J) _ => sq_nonneg (b j))
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0)
    (mul_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]
  exact h.trans ((mul_le_mul_of_nonneg_left hM ha).trans_eq (by ring))

#print axioms opNorm_reindex
#print axioms bilinear_sum_le_opNorm
end Green17.Flattening

namespace Green17.SymmetricChaos
open Green17.Flattening

theorem tendsto_fullFixed_of_old_split {S : Type*} {l : Filter S} {ι : S → Type*}
    [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)] {q d : ℕ}
    {I J K L : S → Type*} [∀ s, Fintype (I s)] [∀ s, Fintype (J s)]
    [∀ s, Fintype (K s)] [∀ s, Fintype (L s)] [∀ s, DecidableEq (J s)] [∀ s, DecidableEq (L s)]
    {A : (s : S) → (Fin d → ι s) → ℝ} {T : (s : S) → (Fin (q+d) → ι s) → ℝ}
    {C H : ℝ} (ha : ∀ᶠ s in l, wordNorm (A s) ≤ C)
    (σ : Equiv.Perm (Fin (q+d)))
    (u : (s : S) → (Fin q → ι s) ≃ I s × K s)
    (v : (s : S) → (Fin d → ι s) ≃ J s × L s)
    (M : (s : S) → Matrix (I s) (J s) ℝ) (N : (s : S) → Matrix (K s) (L s) ℝ)
    (hT : ∀ s, flatten (fun w => T s (w ∘ σ)) = reindexMatrix (u s) (v s) (kroneckerReal (M s) (N s)))
    (hm : Tendsto (fun s => ‖M s‖) l (𝓝 0))
    (hn : ∀ᶠ s in l, hsNorm (N s) ≤ H) :
    Tendsto (fun s => ‖chaosL2 (fullFixed (A s) (T s) σ)‖) l (𝓝 0) := by
  apply tendsto_fullFixed_of_split_op ha σ
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa only [zero_mul] using hm.mul tendsto_const_nhds (b := H))
  filter_upwards [hn] with s hs
  rw [hT s, opNorm_reindex]
  apply (opNorm_kroneckerReal_le _ _).trans
  exact mul_le_mul_of_nonneg_left ((opNorm_le_hsNorm _).trans hs) (norm_nonneg _)

theorem wordNorm_scalar_mul {ι : Type*} [Fintype ι] {q : ℕ}
    (a : ℝ) (B : (Fin q → ι) → ℝ) : wordNorm (fun w => a * B w) = |a| * wordNorm B := by
  unfold wordNorm
  simp only [mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]

theorem norm_fullFixed_of_new_split_le {ι I J : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype I] [Fintype J] [DecidableEq J] {q d : ℕ}
    (A : (Fin d → ι) → ℝ) (T : (Fin (q+d) → ι) → ℝ) (σ : Equiv.Perm (Fin (q+d)))
    (e : (Fin d → ι) ≃ I × J) (D : (Fin q → ι) → ℝ) (a : I → ℝ) (b : J → ℝ)
    (hT : ∀ v w, T (appendWord v w ∘ σ) = D v * a (e w).1 * b (e w).2) :
    ‖chaosL2 (fullFixed A T σ)‖ ≤ Real.sqrt (q.factorial : ℝ) *
      (‖(Matrix.of (fun i j => A (e.symm (i,j))))‖ *
        Real.sqrt (∑ i, a i^2) * Real.sqrt (∑ j, b j^2) * wordNorm D) := by
  let M : Matrix I J ℝ := Matrix.of (fun i j => A (e.symm (i,j)))
  let c : ℝ := ∑ i, ∑ j, M i j * a i * b j
  have he : fullFixed A T σ = fun v => c * D v := by
    funext v
    unfold fullFixed c
    rw [← Fintype.sum_prod_type', Finset.sum_mul]
    apply Fintype.sum_equiv e
    intro w
    rw [hT]
    have hAw : M (e w).1 (e w).2 = A w := by
      change A (e.symm ((e w).1,(e w).2)) = A w
      rw [Prod.eta, Equiv.symm_apply_apply]
    rw [hAw]
    ring
  apply (norm_chaosL2_le _).trans
  rw [he,wordNorm_scalar_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  exact mul_le_mul_of_nonneg_right (bilinear_sum_le_opNorm M a b) (Real.sqrt_nonneg _)

theorem tendsto_fullFixed_of_new_split {S : Type*} {l : Filter S} {ι : S → Type*}
    [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)] {q d : ℕ}
    {I J : S → Type*} [∀ s, Fintype (I s)] [∀ s, Fintype (J s)] [∀ s, DecidableEq (J s)]
    {A : (s : S) → (Fin d → ι s) → ℝ} {T : (s : S) → (Fin (q+d) → ι s) → ℝ}
    (σ : Equiv.Perm (Fin (q+d))) (e : (s : S) → (Fin d → ι s) ≃ I s × J s)
    (D : (s : S) → (Fin q → ι s) → ℝ) (a : (s : S) → I s → ℝ) (b : (s : S) → J s → ℝ)
    (hT : ∀ s v w, T s (appendWord v w ∘ σ) = D s v * a s (e s w).1 * b s (e s w).2)
    {CA CB CD : ℝ} (hCA : 0 ≤ CA) (hCB : 0 ≤ CB)
    (ha : ∀ᶠ s in l, Real.sqrt (∑ i, a s i^2) ≤ CA)
    (hb : ∀ᶠ s in l, Real.sqrt (∑ j, b s j^2) ≤ CB)
    (hd : ∀ᶠ s in l, wordNorm (D s) ≤ CD)
    (hop : Tendsto (fun s => ‖Matrix.of (fun i j => A s ((e s).symm (i,j)))‖) l (𝓝 0)) :
    Tendsto (fun s => ‖chaosL2 (fullFixed (A s) (T s) σ)‖) l (𝓝 0) := by
  have h := (hop.mul (tendsto_const_nhds (x := CA*CB*CD))).const_mul (Real.sqrt (q.factorial : ℝ))
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa only [zero_mul,mul_zero] using h)
  filter_upwards [ha,hb,hd] with s hs₁ hs₂ hs₃
  apply (norm_fullFixed_of_new_split_le _ _ _ _ _ _ _ (hT s)).trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have hh := mul_le_mul (mul_le_mul hs₁ hs₂ (Real.sqrt_nonneg _) hCA) hs₃
    (show 0 ≤ wordNorm (D s) from Real.sqrt_nonneg _) (mul_nonneg hCA hCB)
  calc
    _ = ‖Matrix.of (fun i j => A s ((e s).symm (i,j)))‖ *
        (Real.sqrt (∑ i, a s i^2) * Real.sqrt (∑ j, b s j^2) * wordNorm (D s)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (norm_nonneg _)

#print axioms tendsto_fullFixed_of_new_split
#print axioms tendsto_fullFixed_of_old_split
#print axioms norm_fullFixed_of_new_split_le
end Green17.SymmetricChaos
