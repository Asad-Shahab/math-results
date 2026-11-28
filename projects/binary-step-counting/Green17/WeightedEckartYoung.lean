module
public import Green17.RankCapture
public import Green17.WeightedProjectionRank

/-! Weighted finite Eckart–Young, uniformly over all separated approximants. -/
public section
open scoped BigOperators
namespace Green17
open Classical

/-- Every separated approximation of rank at most r leaves at least the
energy outside a top-r Schmidt subset. -/
theorem schmidt_top_residual_le_separated {A B K R : Type*}
    [Fintype A] [Fintype B] [Fintype K] [Fintype R] [DecidableEq K]
    (u : A → ℝ) (v : B → ℝ) (hu : ∀ x, 0 < u x) (hv : ∀ y, 0 ≤ v y)
    (F : A → B → ℂ) (a : K → A → ℂ) (b : K → B → ℂ) (c : K → ℝ)
    (ha : ∀ i j, finiteWeightedInner u (a i) (a j) = if i = j then 1 else 0)
    (hb : ∀ i j, finiteWeightedInner v (b i) (b j) = if i = j then 1 else 0)
    (hF : ∀ x y, F x y = ∑ i, (c i : ℂ) * (a i x * b i y))
    (hc : (∑ i, c i^2) = rectL2Energy u v F)
    (r : ℕ) (T : Finset K)
    (hT : ∀ p : K → ℝ, (∀ i, 0 ≤ p i ∧ p i ≤ 1) → (∑ i, p i) ≤ r →
      (∑ i, c i^2 * p i) ≤ ∑ i ∈ T, c i^2)
    (hr : Fintype.card R ≤ r) (l : R → A → ℂ) (k : R → B → ℂ) :
    rectL2Energy u v (fun x y => F x y - schmidtTruncation T a b c x y) ≤
      rectL2Energy u v (fun x y => F x y - ∑ j : R, l j x * k j y) := by
  obtain ⟨d,q,hd,hq,hcontract,hres⟩ := weightedProjectionRank u hu l
  let p (i : K) := ∑ t : Fin d, ‖finiteWeightedInner u (a i) (q t)‖ ^ 2
  have hp (i : K) : 0 ≤ p i ∧ p i ≤ 1 := by
    have hnorm (i : K) : (∑ x, u x * ‖a i x‖^2) = 1 := by
      have hh := ha i i
      simp only [ite_true, finiteWeightedInner_self] at hh
      exact_mod_cast hh
    exact ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _, (hcontract (a i)).trans_eq (hnorm i)⟩
  have hP : (∑ i, p i) ≤ r := by
    have H := finiteWeightedOverlap_le_card u (fun x => (hu x).le) a q ha hq
    rw [Fintype.card_fin] at H
    exact H.trans (by exact_mod_cast (hd.trans hr))
  have hcapture : (∑ y : B, v y * ∑ t : Fin d,
      ‖finiteWeightedInner u (fun x => F x y) (q t)‖^2) =
      ∑ i, c i^2 * p i := capturedSchmidt_energy u v F a b c q hb hF
  have hcolumn (y : B) :
      (∑ x : A, u x * ‖F x y‖^2) -
          (∑ t : Fin d, ‖finiteWeightedInner u (fun x => F x y) (q t)‖^2) ≤
        ∑ x : A, u x * ‖F x y - ∑ j : R, l j x * k j y‖^2 := by
    have h := hres (fun x => F x y) (fun j => k j y)
    have he (x : A) : (∑ j : R, k j y * l j x) = ∑ j : R, l j x * k j y := by
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    simpa only [he] using h
  have hmatrix :
      rectL2Energy u v F - (∑ i, c i^2 * p i) ≤
        rectL2Energy u v (fun x y => F x y - ∑ j : R, l j x * k j y) := by
    have hE : (∑ y : B, v y * ∑ x : A, u x * ‖F x y‖^2) = rectL2Energy u v F := by
      unfold rectL2Energy
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      ring
    calc
      _ = ∑ y : B, v y * ((∑ x : A, u x * ‖F x y‖^2) -
          ∑ t : Fin d, ‖finiteWeightedInner u (fun x => F x y) (q t)‖^2) := by
        simp only [mul_sub, Finset.sum_sub_distrib, hE, hcapture]
      _ ≤ ∑ y : B, v y * ∑ x : A, u x * ‖F x y - ∑ j : R, l j x * k j y‖^2 :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hcolumn y) (hv y)
      _ = _ := by
        unfold rectL2Energy
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        rw [← mul_assoc, mul_comm (v y)]
  rw [truncated_schmidt_residual_energy u v F a b c ha hb hF T, hc]
  exact (sub_le_sub_left (hT p hp hP) _).trans hmatrix

/-- One exact weighted Schmidt truncation is optimal simultaneously against
all finite sums of rank at most r. -/
theorem weightedEckartYoung {A B : Type} [Fintype A] [Fintype B]
    (u : A → ℝ) (v : B → ℝ) (hu : ∀ x, 0 < u x) (hv : ∀ y, 0 < v y)
    (F : A → B → ℂ) (r : ℕ) :
    ∃ (eig : A → ℝ) (c : {i // 0 < eig i} → ℝ)
      (a : {i // 0 < eig i} → A → ℂ) (b : {i // 0 < eig i} → B → ℂ)
      (T : Finset {i // 0 < eig i}),
      T.card ≤ r ∧
      (∀ i, 0 < c i) ∧
      (∀ i j, finiteWeightedInner u (a i) (a j) = if i = j then 1 else 0) ∧
      (∀ i j, finiteWeightedInner v (b i) (b j) = if i = j then 1 else 0) ∧
      (∀ x y, F x y = ∑ i, (c i : ℂ) * (a i x * b i y)) ∧
      (∀ i ∈ T, ∀ j ∉ T, c j^2 ≤ c i^2) ∧
      (∀ {R : Type} [Fintype R], Fintype.card R ≤ r → ∀ (l : R → A → ℂ) (k : R → B → ℂ),
        rectL2Energy u v (fun x y => F x y - schmidtTruncation T a b c x y) ≤
          rectL2Energy u v (fun x y => F x y - ∑ j, l j x * k j y)) := by
  classical
  obtain ⟨eig,c,a,b,hc₀,ha,hb,hF,hc⟩ := weightedSchmidt u v hu hv F
  let K := {i : A // 0 < eig i}
  let W (i : K) := c i^2
  obtain ⟨T,_,hcard,hord⟩ := exists_top_weight_subset W (Finset.univ : Finset K) (min r (Fintype.card K))
    (by rw [Finset.card_univ]; exact min_le_right _ _)
  have hT₁ : T.card ≤ r := hcard.le.trans (min_le_left _ _)
  have hord' (i : K) (hi : i ∈ T) (j : K) (hj : j ∉ T) : W j ≤ W i :=
    hord i hi j (Finset.mem_univ j) hj
  refine ⟨eig,c,a,b,T,hT₁,hc₀,ha,hb,hF,hord',?_⟩
  intro R _ hr l k
  have hA (i j : K) : finiteWeightedInner u (a i) (a j) = if i = j then 1 else 0 := by
    by_cases h : i = j <;> simpa [h] using ha i j
  have hB (i j : K) : finiteWeightedInner v (b i) (b j) = if i = j then 1 else 0 := by
    by_cases h : i = j <;> simpa [h] using hb i j
  apply schmidt_top_residual_le_separated u v hu (fun y => (hv y).le) F a b c hA hB hF hc r T _ hr l k
  intro p hp hsum
  apply fractional_weight_le_top_subset W p T (fun i => sq_nonneg (c i)) hp _ hord'
  rw [hcard, Nat.cast_min]
  apply le_min hsum
  simpa using (Finset.sum_le_sum (s := (Finset.univ : Finset K)) fun i _ => (hp i).2)

end Green17
