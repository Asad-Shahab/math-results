module
public import Green17.OneSiteHypercontractive
public import Green17.BoxAverage

/-! Finite 2-to-4 tensorization via weighted Cauchy–Schwarz for the
square of the mixed second moment. -/
public section
open scoped BigOperators
namespace Green17

theorem quartic_mixed_second_le {A B : Type*} [Fintype A] [Fintype B]
    (u : A → ℝ) (v : B → ℝ) (F : A → B → ℝ) (R : A → ℝ)
    (hu : ∀ a, 0 ≤ u a) (hv : ∀ b, 0 ≤ v b) (hR : ∀ a, 0 ≤ R a)
    (h : ∀ a, ∑ b, v b*(F a b)^4 ≤ (R a)^2) :
    (∑ b, v b*(∑ a, u a*(F a b)^2)^2) ≤ (∑ a, u a*R a)^2 := by
  let X (a c : A) := ∑ b, v b*((F a b)^2*(F c b)^2)
  have hX (a c : A) : X a c ≤ R a*R c := by
    let P (b : B) := (F a b)^2*(F c b)^2
    have hc := sum_sq_le_sum_mul_sum_of_pointwise Finset.univ v P
      (fun b => (F a b)^4) (fun b => (F c b)^4)
      (fun b _ => hv b) (fun b _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (fun _ _ => by positivity) (fun _ _ => by positivity)
      (fun b _ => by dsimp only [P]; ring_nf; exact le_rfl)
    have hr : (∑ b, v b*(F a b)^4)*(∑ b, v b*(F c b)^4) ≤ (R a*R c)^2 := by
      rw [mul_pow]
      exact mul_le_mul (h a) (h c) (Finset.sum_nonneg fun b _ => mul_nonneg (hv b) (by positivity))
        (sq_nonneg _)
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (mul_nonneg (hR a) (hR c)) (hc.trans hr)
  calc
    _ = ∑ a, ∑ c, (u a*u c)*X a c := by
      have he (b : B) :
          v b*(∑ a, u a*(F a b)^2)^2 =
          ∑ a, ∑ c, (u a*u c)*(v b*((F a b)^2*(F c b)^2)) := by
        rw [pow_two,Finset.sum_mul_sum,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro c _
        ring
      simp_rw [he]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      simp [X,Finset.mul_sum]
    _ ≤ ∑ a, ∑ c, (u a*u c)*(R a*R c) := by
      exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ =>
        mul_le_mul_of_nonneg_left (hX a c) (mul_nonneg (hu a) (hu c))
    _ = _ := by
      rw [pow_two,Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring

theorem quartic_kernel_tensorize {A B : Type*} [Fintype A] [Fintype B]
    (u : A → ℝ) (v : B → ℝ) (K : A → A → ℝ) (L : B → B → ℝ)
    (hu : ∀ a, 0 ≤ u a) (hv : ∀ b, 0 ≤ v b)
    (hK : ∀ f : A → ℝ, ∑ a, u a*(∑ x, K a x*f x)^4 ≤ (∑ x, u x*(f x)^2)^2)
    (hL : ∀ f : B → ℝ, ∑ b, v b*(∑ y, L b y*f y)^4 ≤ (∑ y, v y*(f y)^2)^2)
    (f : A → B → ℝ) :
    (∑ a, ∑ b, u a*v b*(∑ x, K a x*(∑ y, L b y*f x y))^4) ≤
      (∑ a, ∑ b, u a*v b*(f a b)^2)^2 := by
  let F (a : A) (b : B) := ∑ y, L b y*f a y
  let R (a : A) := ∑ b, v b*(f a b)^2
  have hR (a : A) : 0 ≤ R a := Finset.sum_nonneg fun b _ => mul_nonneg (hv b) (sq_nonneg _)
  have hEq : (∑ a, ∑ b, u a*v b*(∑ x, K a x*F x b)^4) =
      ∑ b, v b*∑ a, u a*(∑ x, K a x*F x b)^4 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  change (∑ a, ∑ b, u a*v b*(∑ x, K a x*F x b)^4) ≤ _
  rw [hEq]
  calc
    _ ≤ ∑ b, v b*(∑ a, u a*(F a b)^2)^2 :=
      Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hK (fun a => F a b)) (hv b)
    _ ≤ (∑ a, u a*R a)^2 := quartic_mixed_second_le u v F R hu hv hR (fun a => hL (f a))
    _ = _ := by simp [R,Finset.mul_sum,mul_assoc]

end Green17
#print axioms Green17.quartic_kernel_tensorize
