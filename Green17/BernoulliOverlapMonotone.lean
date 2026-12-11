module
public import Green17.ProductOverlapMonotone
public import Mathlib.Algebra.BigOperators.Fin

/-! A concrete three-outcome coupling proves monotonicity at every pair of
real Bernoulli densities, including endpoints. -/
public section
open scoped BigOperators
namespace Green17
open Classical

theorem productWord_sum_pushforward {I A B R : Type*}
    [Fintype I] [DecidableEq I] [Fintype A] [Fintype B] [DecidableEq B]
    [CommSemiring R] (g : I → A → B) (u : I → A → R) (F : (I → B) → R) :
    (∑ a : I → A, (∏ i, u i (a i)) * F (fun i => g i (a i))) =
      ∑ b : I → B, (∏ i, ∑ a : A, if g i a = b i then u i a else 0) * F b := by
  classical
  let T (a : I → A) (b : I → B) : R :=
    (if (fun i => g i (a i)) = b then ∏ i, u i (a i) else 0) * F b
  have h₁ (a : I → A) : (∏ i, u i (a i)) * F (fun i => g i (a i)) = ∑ b, T a b := by
    simp only [T, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp_rw [h₁]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  simp only [T, ← Finset.sum_mul]
  congr 1
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : (fun i => g i (a i)) = b
  · rw [ite_eq_left h]
    apply Finset.prod_congr rfl
    intro i _
    rw [ite_eq_left (congrFun h i)]
  · rw [ite_eq_right h]
    symm
    have H : ∃ i, g i (a i) ≠ b i := by
      by_contra! hc
      exact h (funext hc)
    obtain ⟨i,hi⟩ := H
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

@[expose] noncomputable def bernoulliMaskOverlapSq {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S]
    (k : ℝ) (w : I → S → ℝ) (f : (I → S) → ℂ) : ℝ :=
  ∑ b : I → Bool, (∏ i, if b i then k else 1-k) *
    maskExpectedOverlapSq (fun i => b i = true) w f

/-- Outcomes: keep both, keep only in the larger mask, or keep neither. -/
@[expose] noncomputable def maskCouplingWeight (l h : ℝ) : Fin 3 → ℝ :=
  fun a => if a = 0 then l else if a = 1 then h-l else 1-h

def maskCouplingSmall (a : Fin 3) : Bool := decide (a = 0)
def maskCouplingLarge (a : Fin 3) : Bool := decide (a ≠ 2)

theorem maskCouplingWeight_small (l h : ℝ) (b : Bool) :
    (∑ a : Fin 3, if maskCouplingSmall a = b then maskCouplingWeight l h a else 0) =
    if b then l else 1-l := by
  cases b <;> rw [Fin.sum_univ_three] <;>
    norm_num [maskCouplingSmall, maskCouplingWeight]

theorem maskCouplingWeight_large (l h : ℝ) (b : Bool) :
    (∑ a : Fin 3, if maskCouplingLarge a = b then maskCouplingWeight l h a else 0) =
    if b then h else 1-h := by
  cases b <;> rw [Fin.sum_univ_three] <;>
    norm_num [maskCouplingLarge, maskCouplingWeight]

theorem bernoulliMaskOverlapSq_anti {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (l h : ℝ) (hl : 0 ≤ l) (hlh : l ≤ h) (hh : h ≤ 1)
    (w : I → S → ℝ) (f : (I → S) → ℂ)
    (hw : ∀ i a, 0 ≤ w i a) (h1 : ∀ i, ∑ a, w i a = 1) :
    bernoulliMaskOverlapSq h w f ≤ bernoulliMaskOverlapSq l w f := by
  let F (b : I → Bool) := maskExpectedOverlapSq (fun i => b i = true) w f
  have H := maskExpectedOverlapSq_anti_coupled
    (Z := I → Fin 3)
    (fun a i => maskCouplingLarge (a i) = true)
    (fun a i => maskCouplingSmall (a i) = true)
    (fun a => ∏ i, maskCouplingWeight l h (a i))
    (fun a => Finset.prod_nonneg fun i _ => by
      unfold maskCouplingWeight
      split
      · exact hl
      · split
        · exact sub_nonneg.mpr hlh
        · exact sub_nonneg.mpr hh)
    (fun a _ i hi => by
      have s : a i = 0 := of_decide_eq_true hi
      simp [maskCouplingLarge, s])
    w f hw h1
  have Hh := productWord_sum_pushforward (fun _ : I => maskCouplingLarge)
    (fun _ => maskCouplingWeight l h) F
  have Hl := productWord_sum_pushforward (fun _ : I => maskCouplingSmall)
    (fun _ => maskCouplingWeight l h) F
  simp only [maskCouplingWeight_large] at Hh
  simp only [maskCouplingWeight_small] at Hl
  unfold bernoulliMaskOverlapSq
  rw [← Hh, ← Hl]
  exact H

end Green17
#print axioms Green17.productWord_sum_pushforward
#print axioms Green17.bernoulliMaskOverlapSq_anti
