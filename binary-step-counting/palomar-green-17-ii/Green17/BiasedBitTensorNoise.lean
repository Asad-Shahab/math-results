module
public import Green17.BiasedBitNoise
public import Green17.QuarticTensorization
public import Mathlib.Algebra.BigOperators.Fin

/-! Dimension-independent product 2-to-4 inequality from the one-site bound. -/
public section
open scoped BigOperators
namespace Green17

private def finWordConsEquiv (n : ℕ) (A : Type*) :
    (Fin (n+1) → A) ≃ A × (Fin n → A) where
  toFun x := (x 0,fun i => x i.succ)
  invFun x := Fin.cons x.1 x.2
  left_inv x := by funext i; exact Fin.cases (by simp) (fun j => by simp) i
  right_inv x := by ext <;> simp

private theorem finWord_sum_cons {A R : Type*} [Fintype A] [AddCommMonoid R]
    (n : ℕ) (F : (Fin (n+1) → A) → R) :
    (∑ x, F x) = ∑ a : A, ∑ x : Fin n → A, F (Fin.cons a x) := by
  rw [← Fintype.sum_prod_type (fun x : A × (Fin n → A) => F (Fin.cons x.1 x.2))]
  exact Fintype.sum_equiv (finWordConsEquiv n A) _ _ (fun x => congrArg F
    ((finWordConsEquiv n A).left_inv x).symm)

@[expose] noncomputable def tensorWordMass {A : Type*} {n : ℕ}
    (u : A → ℝ) (x : Fin n → A) : ℝ := ∏ i, u (x i)

@[expose] noncomputable def tensorWordNoise {A : Type*} {n : ℕ}
    (T : A → A → ℝ) (x y : Fin n → A) : ℝ := ∏ i, T (x i) (y i)

@[simp] theorem tensorWordMass_cons {A : Type*} {n : ℕ}
    (u : A → ℝ) (a : A) (x : Fin n → A) :
    tensorWordMass u (Fin.cons a x) = u a * tensorWordMass u x := by
  simp [tensorWordMass,Fin.prod_univ_succ]

@[simp] theorem tensorWordNoise_cons {A : Type*} {n : ℕ}
    (T : A → A → ℝ) (a b : A) (x y : Fin n → A) :
    tensorWordNoise T (Fin.cons a x) (Fin.cons b y) = T a b * tensorWordNoise T x y := by
  simp [tensorWordNoise,Fin.prod_univ_succ]

/-- Abstract one-site 2→4 operator bounds tensorize over all finite words. -/
theorem tensorWordNoise_quartic {A : Type*} [Fintype A]
    (u : A → ℝ) (T : A → A → ℝ)
    (hu : ∀ a, 0 ≤ u a)
    (hT : ∀ f : A → ℝ,
      (∑ a, u a * (∑ b, T a b * f b)^4) ≤ (∑ b, u b * (f b)^2)^2)
    (n : ℕ) (f : (Fin n → A) → ℝ) :
    (∑ x, tensorWordMass u x * (∑ y, tensorWordNoise T x y * f y)^4) ≤
      (∑ x, tensorWordMass u x * (f x)^2)^2 := by
  induction n with
  | zero =>
    simp only [tensorWordMass,tensorWordNoise,Finset.univ_eq_empty,Finset.prod_empty,
      Fintype.sum_unique,one_mul,← pow_mul, Nat.reduceMul, le_refl]
  | succ n ih =>
    have h := quartic_kernel_tensorize u (tensorWordMass (n := n) u) T
      (tensorWordNoise T) hu (fun b => Finset.prod_nonneg fun i _ => hu (b i))
      hT ih (fun a b => f (Fin.cons a b))
    rw [finWord_sum_cons n,finWord_sum_cons n]
    simp only [tensorWordMass_cons]
    have he (a : A) (b : Fin n → A) :
        (∑ y, tensorWordNoise T (Fin.cons a b) y*f y) =
        ∑ x : A, T a x * ∑ y : Fin n → A, tensorWordNoise T b y * f (Fin.cons x y) := by
      rw [finWord_sum_cons n]
      simp only [tensorWordNoise_cons,Finset.mul_sum,mul_assoc]
    simp_rw [he]
    exact h

/-- Uniform 2→4 hypercontractive noise at every dimension for a fixed bias. -/
theorem exists_biasedBit_tensorQuartic (p : ℝ) (hp : 0 < p) (hp1 : p < 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ (n : ℕ) (f : (Fin n → Bool) → ℝ),
      (∑ x, tensorWordMass (bernoulliBitMass p) x *
        (∑ y, tensorWordNoise (bitNoiseKernel p θ) x y * f y)^4) ≤
      (∑ x, tensorWordMass (bernoulliBitMass p) x * (f x)^2)^2 := by
  obtain ⟨θ,hθ,hθ1,h⟩ := exists_biasedBit_quartic_noise p hp hp1
  refine ⟨θ,hθ,hθ1, tensorWordNoise_quartic (bernoulliBitMass p) (bitNoiseKernel p θ) ?_ h⟩
  intro a
  cases a <;> simp [bernoulliBitMass,hp.le,hp1.le]

end Green17
