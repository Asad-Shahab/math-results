module
public import Green17.FractionalTopWeights

/-! Weighted rectangular residual algebra for a projected low-rank approximation. -/
public section
open scoped BigOperators
namespace Green17

/-- Parseval for the energy of the visible part of a Schmidt matrix. -/
theorem capturedSchmidt_energy {A B K Q : Type*}
    [Fintype A] [Fintype B] [Fintype K] [Fintype Q] [DecidableEq K]
    (u : A → ℝ) (v : B → ℝ) (F : A → B → ℂ)
    (a : K → A → ℂ) (b : K → B → ℂ) (c : K → ℝ) (q : Q → A → ℂ)
    (hb : ∀ i j, finiteWeightedInner v (b i) (b j) = if i = j then 1 else 0)
    (hF : ∀ x y, F x y = ∑ i, (c i : ℂ) * (a i x * b i y)) :
    (∑ y : B, v y * ∑ k : Q, ‖finiteWeightedInner u (fun x => F x y) (q k)‖ ^ 2) =
      ∑ i : K, c i^2 * ∑ k : Q, ‖finiteWeightedInner u (a i) (q k)‖^2 := by
  have hproj (y : B) (k : Q) :
      finiteWeightedInner u (fun x => F x y) (q k) =
        ∑ i, ((c i : ℂ) * finiteWeightedInner u (a i) (q k)) * b i y := by
    have he : (fun x => F x y) = fun x => ∑ i, ((c i : ℂ) * b i y) * a i x := by
      funext x
      rw [hF]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [he, finiteWeightedInner_sum_left]
    apply Finset.sum_congr rfl
    intro i _
    ring
  calc
    _ = ∑ k : Q, ∑ y : B, v y * ‖finiteWeightedInner u (fun x => F x y) (q k)‖^2 := by
      simp only [Finset.mul_sum]
      exact Finset.sum_comm
    _ = ∑ k : Q, ∑ i : K, ‖(c i : ℂ) * finiteWeightedInner u (a i) (q k)‖^2 := by
      apply Finset.sum_congr rfl
      intro k _
      simp_rw [hproj]
      exact weighted_orthonormal_sum_norm_sq v b _ hb
    _ = _ := by
      simp_rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Finset.mul_sum]
      exact Finset.sum_comm

/-- Product vectors with orthonormal factors are orthonormal on the rectangle. -/
theorem schmidt_rect_orthonormal {A B K : Type*}
    [Fintype A] [Fintype B] [Fintype K] [DecidableEq K]
    (u : A → ℝ) (v : B → ℝ) (a : K → A → ℂ) (b : K → B → ℂ)
    (ha : ∀ i j, finiteWeightedInner u (a i) (a j) = if i = j then 1 else 0)
    (hb : ∀ i j, finiteWeightedInner v (b i) (b j) = if i = j then 1 else 0)
    (i j : K) :
    finiteWeightedInner (fun p : A × B => u p.1 * v p.2)
      (fun p => a i p.1 * b i p.2) (fun p => a j p.1 * b j p.2) =
      if i = j then 1 else 0 := by
  rw [finiteWeightedInner_rect_prod, ha, hb]
  by_cases h : i = j <;> simp [h]

@[expose] noncomputable def schmidtTruncation {A B K : Type*}
    (T : Finset K) (a : K → A → ℂ) (b : K → B → ℂ) (c : K → ℝ) (x : A) (y : B) : ℂ :=
  ∑ i ∈ T, (c i : ℂ) * (a i x * b i y)

/-- The residual from a Schmidt subset is exactly the sum of unkept weights. -/
theorem truncated_schmidt_residual_energy {A B K : Type*}
    [Fintype A] [Fintype B] [Fintype K] [DecidableEq K]
    (u : A → ℝ) (v : B → ℝ) (F : A → B → ℂ) (a : K → A → ℂ) (b : K → B → ℂ) (c : K → ℝ)
    (ha : ∀ i j, finiteWeightedInner u (a i) (a j) = if i = j then 1 else 0)
    (hb : ∀ i j, finiteWeightedInner v (b i) (b j) = if i = j then 1 else 0)
    (hF : ∀ x y, F x y = ∑ i, (c i : ℂ) * (a i x * b i y)) (T : Finset K) :
    rectL2Energy u v (fun x y => F x y - schmidtTruncation T a b c x y) =
      (∑ i : K, c i^2) - ∑ i ∈ T, c i^2 := by
  let d (i : K) : ℂ := if i ∈ T then 0 else c i
  let W (p : A × B) := u p.1 * v p.2
  let P (i : K) (p : A × B) := a i p.1 * b i p.2
  have hP : ∀ i j, finiteWeightedInner W (P i) (P j) = if i = j then 1 else 0 :=
    schmidt_rect_orthonormal u v a b ha hb
  have he (x : A) (y : B) :
      F x y - schmidtTruncation T a b c x y = ∑ i, d i * (a i x * b i y) := by
    rw [hF, schmidtTruncation]
    have hs : (∑ i ∈ Finset.univ \ T, (c i : ℂ) * (a i x * b i y)) +
        (∑ i ∈ T, (c i : ℂ) * (a i x * b i y)) =
        ∑ i, (c i : ℂ) * (a i x * b i y) := Finset.sum_sdiff (Finset.subset_univ T)
    rw [← hs, add_sub_cancel_right]
    have ht : (Finset.univ.filter (fun i : K => i ∉ T)) = Finset.univ \ T := by ext i; simp
    rw [← ht, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i ∈ T <;> simp [d,h]
  unfold rectL2Energy
  simp_rw [he]
  calc
    _ = ∑ p : A × B, W p * ‖∑ i, d i * P i p‖^2 := by simp only [Fintype.sum_prod_type, W,P]
    _ = ∑ i, ‖d i‖^2 := weighted_orthonormal_sum_norm_sq _ _ _ hP
    _ = _ := by
      have h : (∑ i : K, ‖d i‖^2) = ∑ i ∈ Finset.univ \ T, c i^2 := by
        have h' : (Finset.univ.filter (fun i : K => i ∉ T)) = Finset.univ \ T := by ext i; simp
        rw [← h', Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i ∈ T <;> simp [d,hi,Complex.norm_real,Real.norm_eq_abs,sq_abs]
      rw [h]
      have hg : (∑ i ∈ Finset.univ \ T, c i^2) + (∑ i ∈ T, c i^2) =
          ∑ i, c i^2 := Finset.sum_sdiff (Finset.subset_univ T)
      linarith

end Green17
