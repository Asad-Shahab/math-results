module
public import Green17.WeightedSchmidt
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Finite-dimensional Bessel and orthogonal projection in the weighted coordinates. -/

public section
open scoped BigOperators
namespace Green17

private noncomputable def weightedEuclidean {A : Type*} (u : A → ℝ)
    (x : A → ℂ) : EuclideanSpace ℂ A :=
  WithLp.toLp 2 (fun a => (Real.sqrt (u a) : ℂ) * x a)

private noncomputable def unweightedEuclidean {A : Type*} (u : A → ℝ)
    (x : EuclideanSpace ℂ A) (a : A) : ℂ :=
  x a / (Real.sqrt (u a) : ℂ)

private theorem weightedEuclidean_unscale {A : Type*} (u : A → ℝ) (hu : ∀ a, 0 < u a)
    (x : EuclideanSpace ℂ A) :
    weightedEuclidean u (unweightedEuclidean u x) = x := by
  apply PiLp.ext
  intro a
  change (Real.sqrt (u a) : ℂ) * (x a / (Real.sqrt (u a) : ℂ)) = x a
  field_simp [show (Real.sqrt (u a) : ℂ) ≠ 0 by exact_mod_cast (Real.sqrt_pos.2 (hu a)).ne']

private theorem weightedEuclidean_inner {A : Type*} [Fintype A] (u : A → ℝ)
    (hu : ∀ a, 0 ≤ u a) (f g : A → ℂ) :
    inner ℂ (weightedEuclidean u g) (weightedEuclidean u f) = finiteWeightedInner u f g := by
  unfold finiteWeightedInner
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro a _
  change ((Real.sqrt (u a) : ℂ) * f a) * star ((Real.sqrt (u a) : ℂ) * g a) = _
  have h : ((Real.sqrt (u a) : ℂ))^2 = (u a : ℂ) := by exact_mod_cast Real.sq_sqrt (hu a)
  rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← h]
  ring

private theorem weightedEuclidean_norm_sq {A : Type*} [Fintype A] (u : A → ℝ)
    (hu : ∀ a, 0 ≤ u a) (f : A → ℂ) :
    ‖weightedEuclidean u f‖^2 = ∑ a, u a * ‖f a‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro a _
  change ‖(Real.sqrt (u a) : ℂ) * f a‖^2 = _
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hu a)]

/-- Weighted Bessel inequality on a finite alphabet. -/
theorem finiteWeightedBessel {A J : Type*} [Fintype A] [Fintype J] [DecidableEq J]
    (u : A → ℝ) (hu : ∀ a, 0 ≤ u a) (v : J → A → ℂ) (x : A → ℂ)
    (hv : ∀ i j, finiteWeightedInner u (v i) (v j) = if i = j then 1 else 0) :
    (∑ i, ‖finiteWeightedInner u x (v i)‖^2) ≤ ∑ a, u a * ‖x a‖^2 := by
  let V (i : J) := weightedEuclidean u (v i)
  have ho : Orthonormal ℂ V := by
    apply orthonormal_iff_ite.2
    intro i j
    change inner ℂ (weightedEuclidean u (v i)) (weightedEuclidean u (v j)) = _
    rw [weightedEuclidean_inner u hu, hv]
    by_cases hij : i = j
    · subst j; simp
    · simp [hij, Ne.symm hij]
  simpa only [V, weightedEuclidean_inner u hu, weightedEuclidean_norm_sq u hu] using
    ho.sum_inner_products_le (s := Finset.univ) (weightedEuclidean u x)

/-- Total overlap with a weighted orthonormal target family is at most the target's size. -/
theorem finiteWeightedOverlap_le_card {A J K : Type*} [Fintype A] [Fintype J]
    [Fintype K] [DecidableEq J] [DecidableEq K]
    (u : A → ℝ) (hu : ∀ a, 0 ≤ u a) (v : J → A → ℂ) (q : K → A → ℂ)
    (hv : ∀ i j, finiteWeightedInner u (v i) (v j) = if i = j then 1 else 0)
    (hq : ∀ i j, finiteWeightedInner u (q i) (q j) = if i = j then 1 else 0) :
    (∑ i, ∑ k, ‖finiteWeightedInner u (v i) (q k)‖^2) ≤ (Fintype.card K : ℝ) := by
  rw [Finset.sum_comm]
  have hconj (f g : A → ℂ) : star (finiteWeightedInner u f g) = finiteWeightedInner u g f := by
    rw [← weightedEuclidean_inner u hu, ← weightedEuclidean_inner u hu]
    exact inner_conj_symm _ _
  calc
    _ ≤ ∑ k : K, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro k _
      have hb := finiteWeightedBessel u hu v (q k) hv
      have hn : (∑ a, u a * ‖q k a‖ ^ 2) = 1 := by
        apply Complex.ofReal_injective
        rw [← finiteWeightedInner_self, hq]
        simp
      rw [hn] at hb
      have hh (i : J) : ‖finiteWeightedInner u (v i) (q k)‖ =
          ‖finiteWeightedInner u (q k) (v i)‖ := by
        rw [← hconj, norm_star]
      simpa only [hh] using hb
    _ = _ := by simp

/-- The left span of a finite separated approximant admits a weighted orthonormal
basis of cardinality at most the number of terms. Its captured energy is
contractive, and uncaptured energy bounds the error of every approximant in that span. -/
theorem weightedProjectionRank {A J : Type*} [Fintype A] [Fintype J]
    (u : A → ℝ) (hu : ∀ a, 0 < u a) (l : J → A → ℂ) :
    ∃ (d : ℕ) (q : Fin d → A → ℂ), d ≤ Fintype.card J ∧
      (∀ i j, finiteWeightedInner u (q i) (q j) = if i = j then 1 else 0) ∧
      (∀ x : A → ℂ, (∑ k, ‖finiteWeightedInner u x (q k)‖^2) ≤ ∑ a, u a * ‖x a‖^2) ∧
      (∀ (x : A → ℂ) (c : J → ℂ),
        (∑ a, u a * ‖x a‖^2) - (∑ k, ‖finiteWeightedInner u x (q k)‖^2) ≤
          ∑ a, u a * ‖x a - ∑ j, c j * l j a‖^2) := by
  classical
  let W := EuclideanSpace ℂ A
  let L (j : J) : W := weightedEuclidean u (l j)
  let K : Submodule ℂ W := Submodule.span ℂ (Set.range L)
  let d := Module.finrank ℂ K
  let b : OrthonormalBasis (Fin d) ℂ K := stdOrthonormalBasis ℂ K
  let q (k : Fin d) := unweightedEuclidean u (b k : W)
  have hn (a : A) : 0 ≤ u a := (hu a).le
  have hscale (k : Fin d) : weightedEuclidean u (q k) = (b k : W) :=
    weightedEuclidean_unscale u hu _
  have hd : d ≤ Fintype.card J := by
    have hset : Set.range L = ↑(Finset.univ.image L) := by ext j; simp
    change Module.finrank ℂ (Submodule.span ℂ (Set.range L)) ≤ _
    rw [hset]
    exact (finrank_span_finset_le_card _).trans (Finset.card_image_le.trans_eq Finset.card_univ)
  have hq (i j : Fin d) : finiteWeightedInner u (q i) (q j) = if i = j then 1 else 0 := by
    rw [← weightedEuclidean_inner u hn, hscale, hscale]
    change inner ℂ (b j) (b i) = _
    rw [orthonormal_iff_ite.mp b.orthonormal]
    by_cases he : i = j
    · subst j; simp
    · simp [he, Ne.symm he]
  refine ⟨d,q,hd,hq,fun x => finiteWeightedBessel u hn q x hq,?_⟩
  intro x c
  let X : W := weightedEuclidean u x
  let Y : W := weightedEuclidean u (fun a => ∑ j, c j * l j a)
  have hYeq : Y = ∑ j, c j • L j := by
    apply PiLp.ext
    intro a
    change (PiLp.projₗ (𝕜 := ℂ) 2 (fun _ : A => ℂ) a) Y = (PiLp.projₗ (𝕜 := ℂ) 2 (fun _ : A => ℂ) a) (∑ j, c j • L j)
    rw [map_sum]
    simp only [map_smul]
    change (Real.sqrt (u a) : ℂ) * (∑ j, c j * l j a) =
      ∑ j, c j * ((Real.sqrt (u a) : ℂ) * l j a)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hY : Y ∈ K := by
    rw [hYeq]
    exact K.sum_mem fun j _ => K.smul_mem _ (Submodule.subset_span (Set.mem_range_self j))
  have hdifference : X - Y = weightedEuclidean u (fun a => x a - ∑ j, c j * l j a) := by
    apply PiLp.ext
    intro a
    change (Real.sqrt (u a) : ℂ) * x a - (Real.sqrt (u a) : ℂ) * (∑ j, c j * l j a) =
      (Real.sqrt (u a) : ℂ) * (x a - ∑ j, c j * l j a)
    ring
  have hcap : (∑ k, ‖finiteWeightedInner u x (q k)‖^2) =
      ‖K.orthogonalProjectionOnto X‖^2 := by
    rw [← b.sum_sq_norm_inner_right]
    apply Finset.sum_congr rfl
    intro k _
    rw [← weightedEuclidean_inner u hn, hscale]
    change ‖inner ℂ (b k : W) X‖^2 = ‖inner ℂ (b k) (K.orthogonalProjectionOnto X)‖^2
    rw [K.inner_orthogonalProjectionOnto_eq_of_mem_left]
  have hmin : ‖X - K.starProjection X‖ ≤ ‖X-Y‖ := by
    rw [K.starProjection_minimal]
    apply ciInf_le (c := (⟨Y,hY⟩ : K))
    exact ⟨0, by rintro a ⟨y, rfl⟩; exact norm_nonneg _⟩
  have hpy := Submodule.norm_sq_eq_add_norm_sq_starProjection X K
  rw [Submodule.starProjection_orthogonal] at hpy
  rw [hcap, ← weightedEuclidean_norm_sq u hn x,
    ← weightedEuclidean_norm_sq u hn, ← hdifference]
  change ‖X‖^2 - ‖K.orthogonalProjectionOnto X‖^2 ≤ ‖X - Y‖^2
  change ‖X‖^2 = ‖K.orthogonalProjectionOnto X‖^2 + ‖X - K.starProjection X‖^2 at hpy
  nlinarith [norm_nonneg (X - K.starProjection X), norm_nonneg (X - Y)]

end Green17
