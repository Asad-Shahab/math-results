module

public import Green17.WeightedOrthogonality
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Finite weighted Schmidt decomposition by one Hermitian diagonalization. -/

public section

open scoped BigOperators Matrix ComplexConjugate

namespace Green17

open Classical

private theorem weighted_schmidt_inner_unscale {A : Type*} [Fintype A]
    (w : A → ℝ) (hw : ∀ a, 0 < w a) (f g : A → ℂ) :
    finiteWeightedInner w (fun a => f a / (Real.sqrt (w a) : ℂ))
      (fun a => g a / (Real.sqrt (w a) : ℂ)) = ∑ a, f a * star (g a) := by
  unfold finiteWeightedInner
  apply Finset.sum_congr rfl
  intro a _
  have hn : (Real.sqrt (w a) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (hw a)).ne'
  have hs : ((Real.sqrt (w a) : ℂ)) ^ 2 = (w a : ℂ) := by
    exact_mod_cast (Real.sq_sqrt (hw a).le)
  rw [star_div₀, Complex.star_def, Complex.conj_ofReal, ← hs]
  field_simp

private theorem finiteWeightedInner_rect {A B : Type*} [Fintype A] [Fintype B]
    (u : A → ℝ) (v : B → ℝ) (f₁ g₁ : A → ℂ) (f₂ g₂ : B → ℂ) :
    finiteWeightedInner (fun p : A × B => u p.1 * v p.2)
      (fun p => f₁ p.1 * f₂ p.2) (fun p => g₁ p.1 * g₂ p.2) =
      finiteWeightedInner u f₁ g₁ * finiteWeightedInner v f₂ g₂ := by
  unfold finiteWeightedInner
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [Complex.ofReal_mul, star_mul]
  ring

private theorem weighted_schmidt_energy {A B J : Type*}
    [Fintype A] [Fintype B] [Fintype J] [DecidableEq J]
    (u : A → ℝ) (v : B → ℝ)
    (L : J → A → ℂ) (R : J → B → ℂ) (c : J → ℝ)
    (hL : ∀ i j, finiteWeightedInner u (L i) (L j) = if i = j then 1 else 0)
    (hR : ∀ i j, finiteWeightedInner v (R i) (R j) = if i = j then 1 else 0) :
    (∑ a, ∑ b, u a * v b * ‖∑ j, (c j : ℂ) * (L j a * R j b)‖ ^ 2) =
      ∑ j, (c j)^2 := by
  rw [← Fintype.sum_prod_type (fun x : A × B =>
    u x.1 * v x.2 * ‖∑ j, (c j : ℂ) * (L j x.1 * R j x.2)‖ ^ 2)]
  rw [weighted_orthonormal_sum_norm_sq
    (fun x : A × B => u x.1 * v x.2) (fun j x => L j x.1 * R j x.2)]
  · simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · intro j k
    rw [finiteWeightedInner_rect, hL, hR]
    split <;> simp_all

/-- Positive-mass finite rectangle Schmidt decomposition. Zero singular values
are discarded, so the family is empty for a zero array. -/
theorem weightedSchmidt {A B : Type*} [Fintype A] [Fintype B]
    (u : A → ℝ) (v : B → ℝ) (hu : ∀ a, 0 < u a) (hv : ∀ b, 0 < v b)
    (F : A → B → ℂ) :
    ∃ (eig : A → ℝ)
      (c : {j // 0 < eig j} → ℝ) (L : {j // 0 < eig j} → A → ℂ)
      (R : {j // 0 < eig j} → B → ℂ),
      (∀ j, 0 < c j) ∧
      (∀ i j, finiteWeightedInner u (L i) (L j) = if i = j then 1 else 0) ∧
      (∀ i j, finiteWeightedInner v (R i) (R j) = if i = j then 1 else 0) ∧
      (∀ a b, F a b = ∑ j, (c j : ℂ) * (L j a * R j b)) ∧
      (∑ j, (c j)^2) = ∑ a, ∑ b, u a * v b * ‖F a b‖ ^ 2 := by
  classical
  let M : Matrix A B ℂ := fun a b => (Real.sqrt (u a) : ℂ) * (Real.sqrt (v b) : ℂ) * F a b
  let G := M * Mᴴ
  let hG : G.IsHermitian := Matrix.isHermitian_mul_conjTranspose_self M
  let P : Matrix A A ℂ := hG.eigenvectorUnitary
  let T : Matrix A B ℂ := Pᴴ * M
  let eig : A → ℝ := hG.eigenvalues
  have hcol : Pᴴ * P = 1 := Unitary.coe_star_mul_self hG.eigenvectorUnitary
  have hrow : P * Pᴴ = 1 := Unitary.coe_mul_star_self hG.eigenvectorUnitary
  have hdiag : Pᴴ * G * P = Matrix.diagonal (fun i => (eig i : ℂ)) := by
    have he := hG.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] at he
    exact he
  have hT : T * Tᴴ = Matrix.diagonal (fun i => (eig i : ℂ)) := by
    simpa only [T, G, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      using hdiag
  have hTD (i j : A) : (∑ b, T i b * star (T j b)) = if i = j then (eig i : ℂ) else 0 := by
    have he := congrArg (fun N : Matrix A A ℂ => N i j) hT
    rw [Matrix.diagonal_apply] at he
    exact he
  have hnonpos (i : A) (hi : ¬ 0 < eig i) (b : B) : T i b = 0 := by
    have hs := congrArg Complex.re (hTD i i)
    simp only [ite_true, Complex.re_sum, Complex.ofReal_re] at hs
    have re (b : B) : (T i b * star (T i b)).re = ‖T i b‖ ^ 2 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
    simp_rw [re] at hs
    have hb : ‖T i b‖ ^ 2 ≤ ∑ b, ‖T i b‖ ^ 2 :=
      Finset.single_le_sum (f := fun b => ‖T i b‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
    have hz : ‖T i b‖ = 0 := by nlinarith [le_of_not_gt hi, norm_nonneg (T i b)]
    exact norm_eq_zero.mp hz
  have hPM : P * T = M := by
    dsimp only [T]
    rw [← Matrix.mul_assoc, hrow, Matrix.one_mul]
  let J := {j // 0 < eig j}
  let c (j : J) := Real.sqrt (eig j)
  let L (j : J) (a : A) := P a j / (Real.sqrt (u a) : ℂ)
  let R (j : J) (b : B) := (T j b / (c j : ℂ)) / (Real.sqrt (v b) : ℂ)
  have hc (i : J) : 0 < c i := Real.sqrt_pos.2 i.property
  have hcne (i : J) : (c i : ℂ) ≠ 0 := by exact_mod_cast (hc i).ne'
  have hL (i j : J) : finiteWeightedInner u (L i) (L j) = if i = j then 1 else 0 := by
    dsimp only [L]
    rw [weighted_schmidt_inner_unscale u hu]
    have he := congrArg (fun N : Matrix A A ℂ => N (j : A) (i : A)) hcol
    change (∑ a, star (P a j) * P a i) = _ at he
    simp_rw [mul_comm (star (P _ j)) (P _ i)] at he
    rw [Matrix.one_apply] at he
    by_cases hij : i = j
    · subst j
      simpa using he
    · have hji : (j : A) ≠ (i : A) := fun h => hij (Subtype.ext h.symm)
      simpa [hij, hji] using he
  have hR (i j : J) : finiteWeightedInner v (R i) (R j) = if i = j then 1 else 0 := by
    dsimp only [R]
    rw [weighted_schmidt_inner_unscale v hv]
    calc
      _ = (∑ b, T i b * star (T j b)) / ((c i : ℂ) * (c j : ℂ)) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro b _
        rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm]
      _ = _ := by
        rw [hTD]
        by_cases hij : i = j
        · subst j
          have hs : (c i : ℂ) * (c i : ℂ) = (eig i : ℂ) := by
            exact_mod_cast (Real.mul_self_sqrt (le_of_lt i.property))
          simp only [ite_true, hs, div_self (show (eig i : ℂ) ≠ 0 by exact_mod_cast i.property.ne')]
        · have hn : (i : A) ≠ (j : A) := fun h => hij (Subtype.ext h)
          simp [hn, hij]
  have hExpansion (a : A) (b : B) : F a b = ∑ j, (c j : ℂ) * (L j a * R j b) := by
    have hs : (∑ j : J, P a j * T j b) = ∑ j : A, P a j * T j b := by
      let S := Finset.univ.filter (fun j : A => 0 < eig j)
      calc
        _ = ∑ j ∈ S, P a j * T j b :=
          (Finset.sum_subtype S (by simp [S]) (fun j => P a j * T j b)).symm
        _ = _ := by
          apply Finset.sum_subset (Finset.subset_univ S)
          intro j _ hj
          have hn : ¬ 0 < eig j := by simpa [S] using hj
          simp [hnonpos j hn b]
    have hm := congrArg (fun N : Matrix A B ℂ => N a b) hPM
    change (∑ j : A, P a j * T j b) = _ at hm
    have hua : (Real.sqrt (u a) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (hu a)).ne'
    have hvb : (Real.sqrt (v b) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (hv b)).ne'
    calc
      _ = M a b / ((Real.sqrt (u a) : ℂ) * (Real.sqrt (v b) : ℂ)) := by
        change _ = ((Real.sqrt (u a) : ℂ) * (Real.sqrt (v b) : ℂ) * F a b) / _
        field_simp
      _ = (∑ j : J, P a j * T j b) / ((Real.sqrt (u a) : ℂ) * (Real.sqrt (v b) : ℂ)) := by
        rw [hs, hm]
      _ = _ := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro j _
        dsimp [L,R]
        field_simp [hcne j]
  refine ⟨eig,c,L,R,hc,hL,hR,hExpansion,?_⟩
  simpa only [← hExpansion] using (weighted_schmidt_energy u v L R c hL hR).symm

end Green17
