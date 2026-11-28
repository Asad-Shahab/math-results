module
public import Green17.BiasedVoteBridge
public import Green17.BernoulliMismatch

/-! Turning the exact bridge law into an endpoint discrepancy estimate. -/
public section
open scoped BigOperators
namespace Green17
namespace VoteBridge
open Classical

variable {S : Type*} [Fintype S] [DecidableEq S] {n : ℕ}

/-- Interior witness bits on the endpoint intersection J. -/
@[expose] def seen (J : Finset (Fin n)) (u : S) (a : Fin n → S) : J → Bool :=
  fun i => decide (a i.val = u)

theorem seen_fiber_mass (F : Bool → S → Bool → ℝ) (x y : Fin n → Bool)
    (J : Finset (Fin n)) (u : S) (b : J → Bool)
    (hend : ∀ i ∈ J, x i = true ∧ y i = true)
    (ht : ∀ i, (∑ a, F (x i) a (y i)) ≠ 0) :
    (∑ a : Fin n → S, if seen J u a = b then wordCond F x a y else 0) =
      bernoulliWordMass (localCond F true u true) b := by
  let B (i : Fin n) : Bool := if h : i ∈ J then b ⟨i,h⟩ else false
  have he (a : Fin n → S) : seen J u a = b ↔ ∀ i ∈ J, decide (a i = u) = B i := by
    constructor
    · intro h i hi
      simpa [seen, B, hi] using congrFun h ⟨i,hi⟩
    · intro h
      funext i
      simpa [seen, B, i.property] using h i.val i.property
  simp_rw [he]
  rw [wordCond_selected_pattern F x y J u B hend ht]
  unfold bernoulliWordMass bernoulliBitMass
  rw [← Finset.prod_coe_sort]
  apply Finset.prod_congr rfl
  intro i _
  simp [B, i.property]

/-- Test functions of the observed interior indicators have exactly Bernoulli
expectations, not just the same all-on probability. -/
theorem seen_avg (F : Bool → S → Bool → ℝ) (x y : Fin n → Bool)
    (J : Finset (Fin n)) (u : S) (f : (J → Bool) → ℝ)
    (hend : ∀ i ∈ J, x i = true ∧ y i = true)
    (ht : ∀ i, (∑ a, F (x i) a (y i)) ≠ 0) :
    (∑ a : Fin n → S, wordCond F x a y * f (seen J u a)) =
      ∑ b : J → Bool, bernoulliWordMass (localCond F true u true) b * f b := by
  rw [← Finset.sum_fiberwise Finset.univ (seen J u)]
  apply Finset.sum_congr rfl
  intro b _
  rw [← seen_fiber_mass F x y J u b hend ht, Finset.sum_mul, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : seen J u a = b <;> simp [h]

/-- Pointwise reverse subsampling with fixed endpoints and any (possibly
stronger) interior consistency event. The observation quantifier remains
inside the conditioned word space, not inside the independence hypothesis. -/
theorem endpoint_discrepancy_mul_event_le (F : Bool → S → Bool → ℝ) (x y : Fin n → Bool)
    (J : Finset (Fin n)) (u : S) (w : J → ℝ) (M T : ℝ) (good : (Fin n → S) → Prop)
    (hend : ∀ i ∈ J, x i = true ∧ y i = true)
    (ht : ∀ i, (∑ a, F (x i) a (y i)) ≠ 0)
    (hp : 0 < localCond F true u true) (hp1 : localCond F true u true ≤ 1)
    (hM : 0 ≤ M) (hT : 0 ≤ T) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ M)
    (hμ : ∀ a, 0 ≤ wordCond F x a y)
    (hgood : ∀ a, good a → (∑ i, w i * realBit (seen J u a i)) ≤ T) :
    (∑ i, w i) * (∑ a : Fin n → S, if good a then wordCond F x a y else 0) ≤
      2*T/localCond F true u true + 4*M/localCond F true u true := by
  let f (b : J → Bool) : ℝ := if (∑ i, w i * realBit (b i)) ≤ T then 1 else 0
  have h₁ : (∑ a : Fin n → S, if good a then wordCond F x a y else 0) ≤
      ∑ a : Fin n → S, wordCond F x a y * f (seen J u a) := by
    apply Finset.sum_le_sum
    intro a _
    by_cases ha : good a
    · rw [ite_eq_left ha]
      unfold f
      rw [ite_eq_left (hgood a ha), mul_one]
    · rw [ite_eq_right ha]
      apply mul_nonneg (hμ a)
      by_cases hh : (∑ i, w i * realBit (seen J u a i)) ≤ T
      · unfold f; rw [ite_eq_left hh]; norm_num
      · unfold f; rw [ite_eq_right hh]
  rw [seen_avg F x y J u f hend ht] at h₁
  have hb : (∑ b : J → Bool, bernoulliWordMass (localCond F true u true) b * f b) =
      ∑ b : J → Bool, if (∑ i, w i * realBit (b i)) ≤ T then
        bernoulliWordMass (localCond F true u true) b else 0 := by
    apply Finset.sum_congr rfl
    intro b _
    unfold f
    by_cases hh : (∑ i, w i * realBit (b i)) ≤ T <;> simp only [hh, ite_true, ite_false, mul_one, mul_zero]
  rw [hb] at h₁
  have hs : 0 ≤ ∑ i : J, w i := Finset.sum_nonneg fun i _ => (hw i).1
  exact (mul_le_mul_of_nonneg_left h₁ hs).trans
    (bernoulli_reverse_subsample _ M T hp hp1 hM hT w hw)


/-- Average over any nonnegative subprobability of endpoint pairs. The
interior test is evaluated under each exact conditional law separately. -/
theorem avg_endpoint_discrepancy_le {A : Type*} [Fintype A] [Nonempty S]
    (F : Bool → S → Bool → ℝ) (hF : ∀ x a y, 0 < F x a y)
    (x y : A → Fin n → Bool) (J : A → Finset (Fin n)) (u : S)
    (w : (e : A) → J e → ℝ) (pE : A → ℝ) (M T : ℝ)
    (good : A → (Fin n → S) → Prop)
    (hend : ∀ e i, i ∈ J e → x e i = true ∧ y e i = true)
    (hE : ∀ e, 0 ≤ pE e) (hE₁ : (∑ e, pE e) ≤ 1)
    (hM : 0 ≤ M) (hT : 0 ≤ T) (hw : ∀ e i, 0 ≤ w e i ∧ w e i ≤ M)
    (hgood : ∀ e a, good e a → (∑ i, w e i * realBit (seen (J e) u a i)) ≤ T) :
    (∑ e, pE e * (∑ i, w e i) *
      ∑ a : Fin n → S, if good e a then wordCond F (x e) a (y e) else 0) ≤
      2*T/localCond F true u true + 4*M/localCond F true u true := by
  let p := localCond F true u true
  let C := 2*T/p + 4*M/p
  have htotal (a b : Bool) : 0 < ∑ u, F a u b :=
    Finset.sum_pos (fun z _ => hF a z b) Finset.univ_nonempty
  have hp : 0 < p := div_pos (hF true u true) (htotal true true)
  have hp₁ : p ≤ 1 := by
    unfold p localCond
    apply (div_le_one (htotal true true)).2
    exact Finset.single_le_sum (fun a _ => (hF true a true).le) (Finset.mem_univ u)
  have hμ (e : A) (a : Fin n → S) : 0 ≤ wordCond F (x e) a (y e) := by
    rw [wordCond_eq_prod]
    apply Finset.prod_nonneg
    intro i _
    exact div_nonneg (hF _ _ _).le (htotal _ _).le
  calc
    _ ≤ ∑ e, pE e * C := by
      apply Finset.sum_le_sum
      intro e _
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (hE e)
      exact endpoint_discrepancy_mul_event_le F (x e) (y e) (J e) u (w e) M T (good e)
        (hend e) (fun i => (htotal _ _).ne') hp hp₁ hM hT (hw e) (hμ e) (hgood e)
    _ = (∑ e, pE e) * C := (Finset.sum_mul _ _ _).symm
    _ ≤ C := mul_le_of_le_one_left (by dsimp [C]; positivity) hE₁

theorem localTwo_pos (p ℓ : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ < 1) : ∀ x a y, 0 < localTwo p ℓ x a y :=
  fun x a y => mul_pos (biasedBit_kernel_pos p ℓ hp hp1 hℓ hℓ1 x a)
    (biasedBit_kernel_pos p ℓ hp hp1 hℓ hℓ1 a y)

theorem localThree_pos (p ℓ : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ < 1) : ∀ x a y, 0 < localThree p ℓ x a y :=
  fun x a y => mul_pos (mul_pos (biasedBit_kernel_pos p ℓ hp hp1 hℓ hℓ1 x a.1)
    (biasedBit_kernel_pos p ℓ hp hp1 hℓ hℓ1 a.1 a.2))
    (biasedBit_kernel_pos p ℓ hp hp1 hℓ hℓ1 a.2 y)

#print axioms seen_fiber_mass
#print axioms endpoint_discrepancy_mul_event_le
#print axioms avg_endpoint_discrepancy_le


/-- The unconditional path form, without dividing by endpoint mass in the
left-hand side. Each endpoint's initial mass is multiplied by its raw path
weights. -/
theorem avg_raw_endpoint_discrepancy_le {A : Type*} [Fintype A] [Nonempty S]
    (F : Bool → S → Bool → ℝ) (hF : ∀ x a y, 0 < F x a y)
    (x y : A → Fin n → Bool) (J : A → Finset (Fin n)) (u : S)
    (w : (e : A) → J e → ℝ) (base : A → ℝ) (M T : ℝ)
    (good : A → (Fin n → S) → Prop)
    (hend : ∀ e i, i ∈ J e → x e i = true ∧ y e i = true)
    (hb : ∀ e, 0 ≤ base e)
    (hE₁ : (∑ e, base e * ∑ a, wordRaw F (x e) a (y e)) ≤ 1)
    (hM : 0 ≤ M) (hT : 0 ≤ T) (hw : ∀ e i, 0 ≤ w e i ∧ w e i ≤ M)
    (hgood : ∀ e a, good e a → (∑ i, w e i * realBit (seen (J e) u a i)) ≤ T) :
    (∑ e, base e * (∑ i, w e i) *
      ∑ a : Fin n → S, if good e a then wordRaw F (x e) a (y e) else 0) ≤
      2*T/localCond F true u true + 4*M/localCond F true u true := by
  let d (e : A) := ∑ a, wordRaw F (x e) a (y e)
  have hd (e : A) : 0 < d e := by
    apply Finset.sum_pos _ Finset.univ_nonempty
    intro a _
    unfold wordRaw
    exact Finset.prod_pos (fun i _ => hF _ _ _)
  have hde (e : A) : 0 ≤ base e * d e := mul_nonneg (hb e) (hd e).le
  have H := avg_endpoint_discrepancy_le F hF x y J u w (fun e => base e * d e)
    M T good hend hde hE₁ hM hT hw hgood
  have heq (e : A) :
      d e * (∑ a : Fin n → S, if good e a then wordCond F (x e) a (y e) else 0) =
      ∑ a : Fin n → S, if good e a then wordRaw F (x e) a (y e) else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : good e a
    · rw [ite_eq_left h, ite_eq_left h, wordCond]
      change d e * (wordRaw F (x e) a (y e) / d e) = _
      field_simp [(hd e).ne']
    · simp only [h, ite_false, mul_zero]
  refine le_trans ?_ H
  apply Finset.sum_le_sum
  intro e _
  rw [← heq e]
  apply le_of_eq
  ring

/-- Endpoint mass of a stationary two/three-edge path is automatically 1
because the corresponding shorter effective kernel has unit row sums. -/
theorem bernoulli_endpoint_total (p ℓ : ℝ) (n : ℕ) :
    (∑ e : (Fin n → Bool) × (Fin n → Bool),
      bernoulliWordMass p e.1 * tensorWordNoise (bitNoiseKernel p ℓ) e.1 e.2) = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, biasedWord_kernel_total, mul_one]
  exact bernoulliWordMass_total p

#print axioms avg_raw_endpoint_discrepancy_le

end VoteBridge
end Green17

