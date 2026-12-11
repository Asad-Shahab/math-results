module
public import Green17.BiasedBitTensorNoise
public import Green17.FiniteAlphabetNoise

public section
open scoped BigOperators
namespace Green17

private def wordHeadTail (n : ℕ) (A : Type*) :
    (Fin (n + 1) → A) ≃ A × (Fin n → A) where
  toFun x := (x 0, fun i => x i.succ)
  invFun x := Fin.cons x.1 x.2
  left_inv x := by funext i; exact Fin.cases (by simp) (fun j => by simp) i
  right_inv x := by ext <;> simp

private theorem sum_wordHeadTail {A R : Type*} [Fintype A] [AddCommMonoid R]
    (n : ℕ) (F : (Fin (n + 1) → A) → R) :
    (∑ x, F x) = ∑ a : A, ∑ x : Fin n → A, F (Fin.cons a x) := by
  rw [← Fintype.sum_prod_type (fun x : A × (Fin n → A) => F (Fin.cons x.1 x.2))]
  exact Fintype.sum_equiv (wordHeadTail n A) _ _ (fun x => congrArg F
    ((wordHeadTail n A).left_inv x).symm)

@[expose] noncomputable def varyingWordMass {A : Type*} {n : ℕ}
    (u : Fin n → A → ℝ) (x : Fin n → A) : ℝ := ∏ i, u i (x i)

@[expose] noncomputable def varyingWordKernel {A : Type*} {n : ℕ}
    (T : Fin n → A → A → ℝ) (x y : Fin n → A) : ℝ := ∏ i, T i (x i) (y i)

@[simp] theorem varyingWordMass_cons {A : Type*} {n : ℕ}
    (u : Fin (n+1) → A → ℝ) (a : A) (x : Fin n → A) :
    varyingWordMass u (Fin.cons a x) = u 0 a * varyingWordMass (fun i => u i.succ) x := by
  simp [varyingWordMass, Fin.prod_univ_succ]

@[simp] theorem varyingWordKernel_cons {A : Type*} {n : ℕ}
    (T : Fin (n+1) → A → A → ℝ) (a b : A) (x y : Fin n → A) :
    varyingWordKernel T (Fin.cons a x) (Fin.cons b y) =
      T 0 a b * varyingWordKernel (fun i => T i.succ) x y := by
  simp [varyingWordKernel, Fin.prod_univ_succ]

/-- Tensorization allows different probability weights and kernels at every site. -/
theorem varyingWordKernel_quartic {A : Type*} [Fintype A]
    {n : ℕ} (u : Fin n → A → ℝ) (T : Fin n → A → A → ℝ)
    (hu : ∀ i a, 0 ≤ u i a)
    (hT : ∀ i (f : A → ℝ),
      (∑ a, u i a * (∑ b, T i a b * f b)^4) ≤ (∑ b, u i b * (f b)^2)^2)
    (f : (Fin n → A) → ℝ) :
    (∑ x, varyingWordMass u x * (∑ y, varyingWordKernel T x y * f y)^4) ≤
      (∑ x, varyingWordMass u x * (f x)^2)^2 := by
  induction n with
  | zero =>
    simp only [varyingWordMass, varyingWordKernel, Finset.univ_eq_empty, Finset.prod_empty,
      Fintype.sum_unique, one_mul, ← pow_mul, Nat.reduceMul, le_refl]
  | succ n ih =>
    have h := quartic_kernel_tensorize (u 0) (varyingWordMass (fun i : Fin n => u i.succ)) (T 0)
      (varyingWordKernel (fun i : Fin n => T i.succ)) (hu 0)
      (fun b => Finset.prod_nonneg fun i _ => hu i.succ (b i)) (hT 0)
      (ih (fun i => u i.succ) (fun i => T i.succ) (fun i => hu i.succ)
        (fun i => hT i.succ)) (fun a b => f (Fin.cons a b))
    rw [sum_wordHeadTail n, sum_wordHeadTail n]
    simp only [varyingWordMass_cons]
    have he (a : A) (b : Fin n → A) :
        (∑ y, varyingWordKernel T (Fin.cons a b) y * f y) =
        ∑ x : A, T 0 a x * ∑ y : Fin n → A,
          varyingWordKernel (fun i : Fin n => T i.succ) b y * f (Fin.cons x y) := by
      rw [sum_wordHeadTail n]
      simp only [varyingWordKernel_cons, Finset.mul_sum, mul_assoc]
    simp_rw [he]
    exact h

/-- Common retention suffices when each site has a common lower bound on its atom masses. -/
theorem varying_resample_quartic {A : Type*} [Fintype A] [DecidableEq A]
    {n : ℕ} (u : Fin n → A → ℝ) {m θ : ℝ} (hm : 0 < m)
    (hu : ∀ i a, m ≤ u i a) (hmass : ∀ i, ∑ a, u i a = 1)
    (hθ : 0 ≤ θ) (htm : θ ≤ m) (hts : θ ≤ 1/4) (f : (Fin n → A) → ℝ) :
    (∑ x, varyingWordMass u x *
      (∑ y, varyingWordKernel (fun i => FiniteAlphabetNoise.kernel (u i) θ) x y * f y)^4) ≤
      (∑ x, varyingWordMass u x * (f x)^2)^2 := by
  apply varyingWordKernel_quartic u _ (fun i a => hm.le.trans (hu i a))
  intro i g
  simpa only [FiniteAlphabetNoise.kernel_apply] using
    FiniteAlphabetNoise.resample_quartic_le (u i) m θ hm (hu i) (hmass i) hθ htm hts g

#print axioms varying_resample_quartic
end Green17
