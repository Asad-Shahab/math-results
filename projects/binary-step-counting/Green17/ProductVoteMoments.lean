module
public import Green17.VotingBessel
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Fintype.BigOperators

/-! Exact coordinate moments for arbitrarily biased finite products, including
intersections of two independently drawn noisy masks. -/
public section
open scoped BigOperators
namespace Green17
namespace ProductVoteMoments
open Classical VotingBessel
variable {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I]

@[expose] noncomputable def wordMass (w : I → A → ℝ) (x : I → A) : ℝ :=
  ∏ i, w i (x i)

@[expose] def bits (b : I → A → Bool) (i : I) (x : I → A) : Bool := b i (x i)

omit [Fintype A] [DecidableEq I] in
theorem wordMass_nonneg (w : I → A → ℝ) (hw : ∀ i a, 0 ≤ w i a) (x : I → A) :
    0 ≤ wordMass w x :=
  Finset.prod_nonneg fun i _ => hw i (x i)

theorem wordMass_total (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1) :
    ∑ x, wordMass w x = 1 := by
  unfold wordMass
  rw [← Fintype.prod_sum]
  simp [hw]

theorem avg_coord (w : I → A → ℝ) (f : A → ℝ) (i : I)
    (hw : ∀ j, ∑ a, w j a = 1) :
    avg (wordMass w) (fun x => f (x i)) = ∑ a, w i a * f a := by
  let u (j : I) (a : A) := if j = i then f a else 1
  have h (x : I → A) : (∏ j, u j (x j)) = f (x i) := by
    simp [u,Finset.prod_ite_eq']
  unfold avg wordMass
  conv_lhs => simp only [← h, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j a => w j a * u j a)]
  have hloc (j : I) : (∑ a, w j a * u j a) = if j = i then (∑ a, w i a * f a) else 1 := by
    by_cases hj : j = i
    · subst j
      simp [u]
    · simp [u,hj,hw]
  simp [hloc,Finset.prod_ite_eq']

theorem avg_two_coords (w : I → A → ℝ) (f g : A → ℝ) (i j : I)
    (hij : i ≠ j) (hw : ∀ k, ∑ a, w k a = 1) :
    avg (wordMass w) (fun x => f (x i) * g (x j)) =
      (∑ a, w i a * f a) * (∑ a, w j a * g a) := by
  let u (k : I) (a : A) := if k = i then f a else 1
  let v (k : I) (a : A) := if k = j then g a else 1
  have hu (x : I → A) : (∏ k, u k (x k)) = f (x i) := by simp [u,Finset.prod_ite_eq']
  have hv (x : I → A) : (∏ k, v k (x k)) = g (x j) := by simp [v,Finset.prod_ite_eq']
  have H : avg (wordMass w) (fun x => f (x i) * g (x j)) =
      ∏ k, ∑ a, w k a * (u k a * v k a) := by
    unfold avg wordMass
    conv_lhs => simp only [← hu, ← hv, ← Finset.prod_mul_distrib]
    rw [Fintype.prod_sum]
  rw [H]
  have hloc (k : I) : (∑ a, w k a * (u k a * v k a)) =
      (if k = i then (∑ a, w i a * f a) else 1) *
      (if k = j then (∑ a, w j a * g a) else 1) := by
    by_cases hi : k = i
    · subst k
      simp [u,v,hij]
    · by_cases hj : k = j
      · subst k
        simp [u,v,hi]
      · simp [u,v,hi,hj,hw]
  simp only [hloc, Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,ite_true]

theorem bit_mean (w : I → A → ℝ) (b : I → A → Bool)
    (hw : ∀ i, ∑ a, w i a = 1) (i : I) :
    avg (wordMass w) (bit (bits b) i) = ∑ a, w i a * (if b i a then 1 else 0) :=
  avg_coord w (fun a => if b i a then (1 : ℝ) else 0) i hw

theorem bit_pair_mean (w : I → A → ℝ) (b : I → A → Bool)
    (hw : ∀ i, ∑ a, w i a = 1) (i j : I) (hij : i ≠ j) :
    avg (wordMass w) (fun x => bit (bits b) i x * bit (bits b) j x) =
      (∑ a, w i a * (if b i a then 1 else 0)) *
      (∑ a, w j a * (if b j a then 1 else 0)) :=
  avg_two_coords w (fun a => if b i a then (1 : ℝ) else 0)
    (fun a => if b j a then (1 : ℝ) else 0) i j hij hw

#print axioms bit_pair_mean
end ProductVoteMoments
end Green17
