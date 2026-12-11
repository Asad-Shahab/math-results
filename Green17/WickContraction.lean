module
public import Green17.HermiteProduct
public import Mathlib.Tactic.Ring

public section
open scoped BigOperators
namespace Green17.WickContraction
open HermiteProduct HermiteGaussian
variable {ι : Type*} [Fintype ι]

abbrev Pattern (a b : ι → ℕ) := (i : ι) → Fin (min (a i) (b i)+1)

@[expose] def order {a b : ι → ℕ} (k : Pattern a b) : ℕ := ∑ i, (k i).val

@[expose] def degree (a : ι → ℕ) : ℕ := ∑ i, a i

@[expose] def residual {a b : ι → ℕ} (k : Pattern a b) (i : ι) : ℕ :=
  a i + b i - 2 * (k i).val

@[expose] def ways {a b : ι → ℕ} (k : Pattern a b) : ℕ :=
  ∏ i, (k i).val.factorial * (a i).choose (k i).val * (b i).choose (k i).val

omit [Fintype ι] in
theorem pointwise_bound {a b : ι → ℕ} (k : Pattern a b) (i : ι) :
    (k i).val ≤ a i ∧ (k i).val ≤ b i := by
  have h : (k i).val ≤ min (a i) (b i) := Nat.lt_succ_iff.mp (k i).isLt
  exact ⟨h.trans (min_le_left ..), h.trans (min_le_right ..)⟩

theorem order_bounds {a b : ι → ℕ} (k : Pattern a b) : order k ≤ min (degree a) (degree b) := by
  exact le_min (Finset.sum_le_sum fun i _ => (pointwise_bound k i).1)
    (Finset.sum_le_sum fun i _ => (pointwise_bound k i).2)

theorem degree_residual_add {a b : ι → ℕ} (k : Pattern a b) :
    degree (residual k) + 2 * order k = degree a + degree b := by
  unfold degree order
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have h := pointwise_bound k i
  unfold residual
  omega

theorem degree_residual {a b : ι → ℕ} (k : Pattern a b) :
    degree (residual k) = degree a + degree b - 2 * order k := by
  have h := degree_residual_add k
  omega

theorem raw_mul [DecidableEq ι] (a b : ι → ℕ) (x : ι → ℝ) :
    raw a x * raw b x =
      ∑ k : Pattern a b, (ways k : ℝ) * raw (residual k) x := by
  have h := HermiteWick.multivariate_hermite_mul_linearization a b x
  have hH (n : ℕ) (x : ℝ) : HermiteWick.hermiteAt n x = H n x := rfl
  simp only [hH, nsmul_eq_mul, Finset.prod_mul_distrib, ← Nat.cast_prod] at h
  simpa only [raw, ways, residual, Finset.prod_mul_distrib] using h

@[expose] noncomputable def normalizedWeight {a b : ι → ℕ} (k : Pattern a b) : ℝ :=
  (ways k : ℝ) * Real.sqrt (factorialWeight (residual k)) /
    (Real.sqrt (factorialWeight a) * Real.sqrt (factorialWeight b))

theorem ψ_mul [DecidableEq ι] (a b : ι → ℕ) (x : ι → ℝ) :
    ψ a x * ψ b x = ∑ k : Pattern a b, normalizedWeight k * ψ (residual k) x := by
  have h : ψ a x * ψ b x =
    ((Real.sqrt (factorialWeight a))⁻¹ * (Real.sqrt (factorialWeight b))⁻¹) *
      (raw a x * raw b x) := by simp only [ψ]; ring
  rw [h, raw_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hR := Real.sqrt_ne_zero'.mpr (factorialWeight_pos (residual k))
  simp only [normalizedWeight, ψ, div_eq_mul_inv, mul_inv]
  calc
    _ = (ways k : ℝ) *
      ((Real.sqrt (factorialWeight a))⁻¹ * (Real.sqrt (factorialWeight b))⁻¹) *
      (Real.sqrt (factorialWeight (residual k)) *
       (Real.sqrt (factorialWeight (residual k)))⁻¹) * raw (residual k) x := by
         rw [mul_inv_cancel₀ hR]; ring
    _ = _ := by ring

def noPair (a b : ι → ℕ) : Pattern a b := fun _ => ⟨0, Nat.zero_lt_succ _⟩

theorem order_eq_zero_iff {a b : ι → ℕ} (k : Pattern a b) : order k = 0 ↔ k = noPair a b := by
  constructor
  · intro h
    funext i
    exact Fin.ext ((Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ i))
  · rintro rfl
    simp [order, noPair]

omit [Fintype ι] in
theorem noPair_residual (a b : ι → ℕ) : residual (noPair a b) = a + b := by
  funext i
  simp [residual, noPair]

theorem noPair_ways (a b : ι → ℕ) : ways (noPair a b) = 1 := by
  simp [ways, noPair]

def allPair (a : ι → ℕ) : Pattern a a :=
  fun i => ⟨a i, by simp⟩

omit [Fintype ι] in
theorem allPair_residual (a : ι → ℕ) : residual (allPair a) = 0 := by
  funext i
  change a i + a i - 2 * a i = 0
  omega

theorem allPair_ways (a : ι → ℕ) : (ways (allPair a) : ℝ) = factorialWeight a := by
  simp [ways,allPair,factorialWeight]

theorem raw_zero (x : ι → ℝ) : raw (0 : ι → ℕ) x = 1 := by
  simp [raw,H]

theorem ψ_zero (x : ι → ℝ) : ψ (0 : ι → ℕ) x = 1 := by
  simp [ψ,raw_zero,factorialWeight]

theorem full_pair_term (a : ι → ℕ) (x : ι → ℝ) :
    normalizedWeight (allPair a) * ψ (residual (allPair a)) x = 1 := by
  rw [allPair_residual, ψ_zero, mul_one]
  unfold normalizedWeight
  have h := factorialWeight_pos a
  rw [allPair_ways, allPair_residual, ← pow_two, Real.sq_sqrt h.le]
  have hz : factorialWeight (0 : ι → ℕ) = 1 := by simp [factorialWeight]
  rw [hz, Real.sqrt_one, mul_one, div_self h.ne']

omit [Fintype ι] in
theorem residual_eq_zero {a b : ι → ℕ} (k : Pattern a b) (h : residual k = 0) :
    a = b ∧ ∀ i, (k i).val = a i := by
  have h' (i) : a i + b i - 2 * (k i).val = 0 := congrFun h i
  constructor
  · funext i
    have := pointwise_bound k i
    have := h' i
    omega
  · intro i
    have := pointwise_bound k i
    have := h' i
    omega

theorem zero_pair_term (a b : ι → ℕ) (x : ι → ℝ) :
    normalizedWeight (noPair a b) * ψ (residual (noPair a b)) x =
      (Real.sqrt (factorialWeight (a+b)) /
        (Real.sqrt (factorialWeight a) * Real.sqrt (factorialWeight b))) * ψ (a+b) x := by
  simp [normalizedWeight, noPair_residual, noPair_ways]

theorem all_of_both_orders {a b : ι → ℕ} (k : Pattern a b)
    (ha : order k = degree a) (hb : order k = degree b) :
    ∃ h : a = b, h ▸ k = allPair b := by
  have hR : degree (residual k) = 0 := by
    rw [degree_residual, ← ha, ← hb]
    omega
  have hz : residual k = 0 := by
    funext i
    exact (Finset.sum_eq_zero_iff.mp hR) i (Finset.mem_univ i)
  obtain ⟨h, hk⟩ := residual_eq_zero k hz
  subst b
  refine ⟨rfl, ?_⟩
  funext i
  exact Fin.ext (hk i)

theorem ψ_mul_disjoint [DecidableEq ι] (a b : ι → ℕ)
    (hab : ∀ i, min (a i) (b i) = 0) (x : ι → ℝ) :
    ψ a x * ψ b x =
      (Real.sqrt (factorialWeight (a+b)) /
        (Real.sqrt (factorialWeight a) * Real.sqrt (factorialWeight b))) * ψ (a+b) x := by
  rw [ψ_mul]
  rw [Finset.sum_eq_single (noPair a b)]
  · exact zero_pair_term a b x
  · intro k _ hne
    exfalso
    apply hne
    funext i
    apply Fin.ext
    have h := (k i).isLt
    change (k i).val = 0
    have he := hab i
    omega
  · simp

theorem finite_expansion_mul [DecidableEq ι] {A B : Type*} [Fintype A] [Fintype B]
    (a : A → ι → ℕ) (b : B → ι → ℕ) (c : A → ℝ) (d : B → ℝ) (x : ι → ℝ) :
    (∑ i, c i * ψ (a i) x) * (∑ j, d j * ψ (b j) x) =
      ∑ i, ∑ j, ∑ k : Pattern (a i) (b j),
        (c i * d j * normalizedWeight k) * ψ (residual k) x := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  calc
    _ = (c i * d j) * (ψ (a i) x * ψ (b j) x) := by ring
    _ = _ := by rw [ψ_mul, Finset.mul_sum]; simp_rw [mul_assoc]

#print axioms finite_expansion_mul
#print axioms ψ_mul
#print axioms degree_residual
#print axioms full_pair_term
end Green17.WickContraction
