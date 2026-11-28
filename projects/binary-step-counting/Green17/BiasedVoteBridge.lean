module
public import Green17.BiasedVotePath
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Push

/-! Endpoint-conditioned two- and three-edge vote paths. The endpoint words
need not agree everywhere: the conditional law always factors by index. -/
public section
open scoped BigOperators
namespace Green17
namespace VoteBridge

@[expose] noncomputable def localTwo (p ℓ : ℝ) (x a y : Bool) : ℝ :=
  bitNoiseKernel p ℓ x a * bitNoiseKernel p ℓ a y

@[expose] noncomputable def localThree (p ℓ : ℝ) (x : Bool) (a : Bool × Bool) (y : Bool) : ℝ :=
  bitNoiseKernel p ℓ x a.1 * bitNoiseKernel p ℓ a.1 a.2 * bitNoiseKernel p ℓ a.2 y

theorem localTwo_total (p ℓ : ℝ) (x y : Bool) :
    (∑ a, localTwo p ℓ x a y) = bitNoiseKernel p (ℓ^2) x y := by
  cases x <;> cases y <;> simp [localTwo, bitNoiseKernel, bernoulliBitMass] <;> ring

theorem localThree_total (p ℓ : ℝ) (x y : Bool) :
    (∑ a, localThree p ℓ x a y) = bitNoiseKernel p (ℓ^3) x y := by
  rw [Fintype.sum_prod_type]
  cases x <;> cases y <;> simp [localThree, bitNoiseKernel, bernoulliBitMass] <;> ring

@[expose] noncomputable def localCond {S : Type*} [Fintype S]
    (F : Bool → S → Bool → ℝ) (x : Bool) (a : S) (y : Bool) : ℝ :=
  F x a y / ∑ u, F x u y

@[expose] noncomputable def wordRaw {S : Type*} {n : ℕ}
    (F : Bool → S → Bool → ℝ) (x : Fin n → Bool) (a : Fin n → S) (y : Fin n → Bool) : ℝ :=
  ∏ i, F (x i) (a i) (y i)

@[expose] noncomputable def wordCond {S : Type*} [Fintype S] {n : ℕ}
    (F : Bool → S → Bool → ℝ) (x : Fin n → Bool) (a : Fin n → S) (y : Fin n → Bool) : ℝ :=
  wordRaw F x a y / ∑ u, wordRaw F x u y

/-- The endpoint normalizing mass is the product of the local endpoint masses. -/
theorem wordRaw_total {S : Type*} [Fintype S] {n : ℕ}
    (F : Bool → S → Bool → ℝ) (x y : Fin n → Bool) :
    (∑ a, wordRaw F x a y) = ∏ i, ∑ a, F (x i) a (y i) := by
  exact (Fintype.prod_sum (fun i a => F (x i) a (y i))).symm

/-- The conditional word law is the product of the coordinate bridge laws. -/
theorem wordCond_eq_prod {S : Type*} [Fintype S] {n : ℕ}
    (F : Bool → S → Bool → ℝ) (x y : Fin n → Bool) (a : Fin n → S) :
    wordCond F x a y = ∏ i, localCond F (x i) (a i) (y i) := by
  unfold wordCond
  rw [wordRaw_total]
  unfold wordRaw localCond
  rw [Finset.prod_div_distrib]

theorem localCond_total {S : Type*} [Fintype S]
    (F : Bool → S → Bool → ℝ) (x y : Bool) (h : (∑ a, F x a y) ≠ 0) :
    (∑ a, localCond F x a y) = 1 := by
  unfold localCond
  rw [← Finset.sum_div, div_self h]

theorem wordCond_total {S : Type*} [Fintype S] {n : ℕ}
    (F : Bool → S → Bool → ℝ) (x y : Fin n → Bool)
    (h : ∀ i, (∑ a, F (x i) a (y i)) ≠ 0) :
    (∑ a, wordCond F x a y) = 1 := by
  simp_rw [wordCond_eq_prod]
  rw [← Fintype.prod_sum (fun i a => localCond F (x i) a (y i))]
  simp only [localCond_total _ _ _ (h _), Finset.prod_const_one]

/-- The unnormalized tensor path agrees exactly with the two-edge path
kernel, after fixing both endpoint words. -/
theorem wordRaw_two {n : ℕ} (p ℓ : ℝ) (x a y : Fin n → Bool) :
    wordRaw (localTwo p ℓ) x a y =
      tensorWordNoise (bitNoiseKernel p ℓ) x a *
        tensorWordNoise (bitNoiseKernel p ℓ) a y := by
  simp [wordRaw, localTwo, tensorWordNoise, Finset.prod_mul_distrib]

/-- A single word of pairs is the choice of the two interior words. -/
theorem wordRaw_three {n : ℕ} (p ℓ : ℝ) (x y : Fin n → Bool) (a : Fin n → Bool × Bool) :
    wordRaw (localThree p ℓ) x a y =
      tensorWordNoise (bitNoiseKernel p ℓ) x (fun i => (a i).1) *
        tensorWordNoise (bitNoiseKernel p ℓ) (fun i => (a i).1) (fun i => (a i).2) *
        tensorWordNoise (bitNoiseKernel p ℓ) (fun i => (a i).2) y := by
  simp [wordRaw, localThree, tensorWordNoise, Finset.prod_mul_distrib]

theorem localTwo_on (p ℓ : ℝ) :
    localCond (localTwo p ℓ) true true true =
      (ℓ + (1-ℓ)*p)^2 / (ℓ^2 + (1-ℓ^2)*p) := by
  rw [localCond, localTwo_total]
  simp [localTwo, bitNoiseKernel, bernoulliBitMass, pow_two]

theorem localThree_on (p ℓ : ℝ) :
    localCond (localThree p ℓ) true (true,true) true =
      (ℓ + (1-ℓ)*p)^3 / (ℓ^3 + (1-ℓ^3)*p) := by
  rw [localCond, localThree_total]
  simp [localThree, bitNoiseKernel, bernoulliBitMass, pow_succ]

theorem localTwo_endpoint_pos (p ℓ : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ < 1) (x y : Bool) :
    0 < ∑ a, localTwo p ℓ x a y := by
  rw [localTwo_total]
  exact biasedBit_kernel_pos p _ hp hp1 (sq_nonneg _) (by nlinarith) x y

theorem localThree_endpoint_pos (p ℓ : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ < 1) (x y : Bool) :
    0 < ∑ a, localThree p ℓ x a y := by
  rw [localThree_total]
  exact biasedBit_kernel_pos p _ hp hp1 (pow_nonneg hℓ _) (pow_lt_one₀ hℓ hℓ1 (by decide)) x y


/-- A fixed positive initial endpoint mass cancels from Bayes' ratio. -/
theorem wordCond_cancel_initial {S : Type*} [Fintype S] {n : ℕ}
    (F : Bool → S → Bool → ℝ) (x y : Fin n → Bool) (a : Fin n → S)
    (c : ℝ) (hc : c ≠ 0) :
    (c * wordRaw F x a y) / (∑ u, c * wordRaw F x u y) =
      wordCond F x a y := by
  rw [← Finset.mul_sum, mul_div_mul_left _ _ hc, wordCond]

/-- Any local tests on the interior choices satisfy the product probability law. -/
theorem wordCond_event_prod {S : Type*} [Fintype S] {n : ℕ}
    (F : Bool → S → Bool → ℝ) (x y : Fin n → Bool)
    (test : Fin n → S → Prop) [∀ i u, Decidable (test i u)] :
    (∑ a : Fin n → S, if ∀ i, test i (a i) then wordCond F x a y else 0) =
      ∏ i : Fin n, ∑ u : S, if test i u then localCond F (x i) u (y i) else 0 := by
  let f (i : Fin n) (u : S) := if test i u then localCond F (x i) u (y i) else 0
  rw [Fintype.prod_sum f]
  apply Finset.sum_congr rfl
  intro a _
  by_cases he : ∀ i, test i (a i)
  · rw [ite_eq_left he, wordCond_eq_prod]
    simp [f, he]
  · push Not at he
    obtain ⟨i, hi⟩ := he
    rw [ite_eq_right (fun h => hi (h i))]
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [f, hi]

/-- On any selected coordinates whose endpoints are both true, requiring a
particular interior choice at every selected coordinate has probability
the common single-coordinate probability raised to the subset size. -/
theorem wordCond_selected_choice {S : Type*} [Fintype S] [DecidableEq S] {n : ℕ}
    (F : Bool → S → Bool → ℝ) (x y : Fin n → Bool) (J : Finset (Fin n)) (u : S)
    (hend : ∀ i ∈ J, x i = true ∧ y i = true)
    (ht : ∀ i, (∑ a, F (x i) a (y i)) ≠ 0) :
    (∑ a : Fin n → S, if ∀ i ∈ J, a i = u then wordCond F x a y else 0) =
      (localCond F true u true)^J.card := by
  rw [wordCond_event_prod F x y (fun i z => i ∈ J → z = u)]
  have h (i : Fin n) :
      (∑ a : S, if i ∈ J → a = u then localCond F (x i) a (y i) else 0) =
        if i ∈ J then localCond F true u true else 1 := by
    by_cases hi : i ∈ J
    · obtain ⟨hx,hy⟩ := hend i hi
      simp [hi,hx,hy,Finset.sum_ite_eq']
    · simp [hi, localCond_total _ _ _ (ht i)]
  simp_rw [h]
  rw [← Finset.prod_filter]
  have eq : (Finset.univ.filter fun i => i ∈ J) = J := by ext i; simp
  rw [eq, Finset.prod_const]


theorem localCond_not_eq {S : Type*} [Fintype S] [DecidableEq S]
    (F : Bool → S → Bool → ℝ) (x y : Bool) (u : S) (ht : (∑ a, F x a y) ≠ 0) :
    (∑ a : S, if a ≠ u then localCond F x a y else 0) = 1 - localCond F x u y := by
  have h : (∑ a : S, ((if a ≠ u then localCond F x a y else 0) +
      (if a = u then localCond F x a y else 0))) = 1 := by
    rw [← localCond_total F x y ht]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : a = u <;> simp [ha]
  rw [Finset.sum_add_distrib] at h
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  linarith

/-- On the common endpoint intersection, the indicator of the given interior
choice is a product Bernoulli vector with the same parameter on each index. -/
theorem wordCond_selected_pattern {S : Type*} [Fintype S] [DecidableEq S] {n : ℕ}
    (F : Bool → S → Bool → ℝ) (x y : Fin n → Bool) (J : Finset (Fin n)) (u : S)
    (pattern : Fin n → Bool)
    (hend : ∀ i ∈ J, x i = true ∧ y i = true)
    (ht : ∀ i, (∑ a, F (x i) a (y i)) ≠ 0) :
    (∑ a : Fin n → S, if ∀ i ∈ J, decide (a i = u) = pattern i then wordCond F x a y else 0) =
      ∏ i ∈ J, if pattern i then localCond F true u true else 1 - localCond F true u true := by
  rw [wordCond_event_prod F x y (fun i z => i ∈ J → decide (z = u) = pattern i)]
  have h (i : Fin n) :
      (∑ a : S, if i ∈ J → decide (a = u) = pattern i then localCond F (x i) a (y i) else 0) =
        if i ∈ J then
          (if pattern i then localCond F true u true else 1 - localCond F true u true)
        else 1 := by
    by_cases hi : i ∈ J
    · obtain ⟨hx,hy⟩ := hend i hi
      cases pattern i
      · simp only [hi, true_implies, hx, hy, decide_eq_false_iff_not, ite_true, Bool.false_eq_true, ite_false]
        exact localCond_not_eq F true true u (by simpa [hx,hy] using ht i)
      · simp [hi,hx,hy,Finset.sum_ite_eq']
    · simp [hi, localCond_total _ _ _ (ht i)]
  simp_rw [h]
  rw [← Finset.prod_filter]
  have eq : (Finset.univ.filter fun i => i ∈ J) = J := by ext i; simp
  rw [eq]


theorem localTwo_on_pos (p ℓ : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ < 1) :
    0 < localCond (localTwo p ℓ) true true true := by
  apply div_pos _ (localTwo_endpoint_pos p ℓ hp hp1 hℓ hℓ1 true true)
  unfold localTwo
  exact mul_pos (biasedBit_kernel_pos p ℓ hp hp1 hℓ hℓ1 _ _)
    (biasedBit_kernel_pos p ℓ hp hp1 hℓ hℓ1 _ _)

theorem localThree_on_pos (p ℓ : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ < 1) :
    0 < localCond (localThree p ℓ) true (true,true) true := by
  apply div_pos _ (localThree_endpoint_pos p ℓ hp hp1 hℓ hℓ1 true true)
  unfold localThree
  exact mul_pos (mul_pos (biasedBit_kernel_pos p ℓ hp hp1 hℓ hℓ1 _ _)
    (biasedBit_kernel_pos p ℓ hp hp1 hℓ hℓ1 _ _))
    (biasedBit_kernel_pos p ℓ hp hp1 hℓ hℓ1 _ _)

theorem wordRaw_two_endpoint (p ℓ : ℝ) {n : ℕ} (x y : Fin n → Bool) :
    (∑ a, wordRaw (localTwo p ℓ) x a y) =
      tensorWordNoise (bitNoiseKernel p (ℓ^2)) x y := by
  rw [wordRaw_total]
  simp only [localTwo_total, tensorWordNoise]

theorem wordRaw_three_endpoint (p ℓ : ℝ) {n : ℕ} (x y : Fin n → Bool) :
    (∑ a, wordRaw (localThree p ℓ) x a y) =
      tensorWordNoise (bitNoiseKernel p (ℓ^3)) x y := by
  rw [wordRaw_total]
  simp only [localThree_total, tensorWordNoise]

#print axioms localTwo_on
#print axioms localThree_on
#print axioms wordCond_selected_pattern
#print axioms wordCond_eq_prod
#print axioms wordCond_cancel_initial
#print axioms wordCond_selected_choice

end VoteBridge
end Green17

