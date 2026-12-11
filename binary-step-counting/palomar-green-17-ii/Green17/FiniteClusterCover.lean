module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Bounded-overlap covers turn close correlated pairs into a large
cluster, assuming the small-set estimate. This needs no grid integration. -/
public section
open scoped BigOperators
namespace Green17
open Classical

@[expose] noncomputable def finiteSubsetMass {X : Type*} [Fintype X]
    (μ : X → ℝ) (A : Finset X) : ℝ := ∑ x ∈ A, μ x

@[expose] noncomputable def finitePairEventMass {X : Type*} [Fintype X]
    (ν : X × X → ℝ) (A : X × X → Prop) : ℝ :=
  ∑ x : X × X, if A x then ν x else 0

theorem finite_cover_mass_le_multiplicity {X K : Type*}
    [Fintype X] [DecidableEq X] (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (hμ1 : ∑ x, μ x = 1) (T : Finset K) (A : K → Finset X) (B : ℝ)
    (hB : ∀ x, ((T.filter fun k => x ∈ A k).card : ℝ) ≤ B) :
    (∑ k ∈ T, finiteSubsetMass μ (A k)) ≤ B := by
  have hp (k : K) : finiteSubsetMass μ (A k) = ∑ x : X, if x ∈ A k then μ x else 0 := by
    unfold finiteSubsetMass
    rw [← Finset.sum_filter]
    congr 1
    ext x
    simp
  simp_rw [hp]
  rw [Finset.sum_comm]
  calc
    _ = ∑ x : X, ((T.filter fun k => x ∈ A k).card : ℝ) * μ x := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ x : X, B*μ x := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hB x) (hμ x)
    _ = _ := by rw [← Finset.mul_sum,hμ1,mul_one]

/-- If close pairs lie together in some cover cell, every point belongs to
at most B cells, and ν(A×A)≤μ(A)^(1+c), then one cell has mass at least
(ε/B)^(1/c). -/
theorem finite_cluster_mass_of_cover {X K : Type*}
    [Fintype X] [DecidableEq X] (μ : X → ℝ) (ν : X × X → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1) (hν : ∀ x, 0 ≤ ν x)
    (T : Finset K) (A : K → Finset X) (Close : X × X → Prop)
    (B c ε : ℝ) (hB₀ : 0 < B) (hc : 0 < c) (hε : 0 < ε)
    (hB : ∀ x, ((T.filter fun k => x ∈ A k).card : ℝ) ≤ B)
    (hclose : ∀ x, Close x → ∃ k ∈ T, x.1 ∈ A k ∧ x.2 ∈ A k)
    (hsmall : ∀ k ∈ T, finitePairEventMass ν (fun x => x.1 ∈ A k ∧ x.2 ∈ A k) ≤
      (finiteSubsetMass μ (A k))^(1+c))
    (hm : ε ≤ finitePairEventMass ν Close) :
    ∃ k ∈ T, (ε/B)^(1/c) ≤ finiteSubsetMass μ (A k) := by
  have hpair : finitePairEventMass ν Close ≤
      ∑ k ∈ T, finitePairEventMass ν (fun x => x.1 ∈ A k ∧ x.2 ∈ A k) := by
    unfold finitePairEventMass
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro x _
    by_cases hx : Close x
    · obtain ⟨k,hk,hA⟩ := hclose x hx
      rw [ite_eq_left hx]
      let G (j : K) : ℝ := @ite ℝ (x.1 ∈ A j ∧ x.2 ∈ A j)
        (Classical.propDecidable _) (ν x) 0
      change ν x ≤ ∑ j ∈ T, G j
      have hG : G k = ν x := by simp [G,hA]
      rw [← hG]
      exact Finset.single_le_sum (fun j _ => by dsimp [G]; split <;> simp [hν]) hk
    · simp only [hx,ite_false]
      exact Finset.sum_nonneg fun k _ => by split <;> simp [hν]
  have hεsum := hm.trans (hpair.trans (Finset.sum_le_sum hsmall))
  have hT : T.Nonempty := by
    by_contra! hn
    rw [hn,Finset.sum_empty] at hεsum
    exact (not_le_of_gt hε) hεsum
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image T (fun k => finiteSubsetMass μ (A k)) hT
  let M := finiteSubsetMass μ (A j)
  have hn (k : K) : 0 ≤ finiteSubsetMass μ (A k) := Finset.sum_nonneg fun x _ => hμ x
  have hh : ∑ k ∈ T, (finiteSubsetMass μ (A k))^(1+c) ≤ M^c*B := by
    calc
      _ ≤ ∑ k ∈ T, M^c * finiteSubsetMass μ (A k) := by
        apply Finset.sum_le_sum
        intro k hk
        rw [Real.rpow_add_of_nonneg (hn k) zero_le_one hc.le,Real.rpow_one,mul_comm]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hn k) (hmax k hk) hc.le) (hn k)
      _ = M^c * ∑ k ∈ T, finiteSubsetMass μ (A k) := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (finite_cover_mass_le_multiplicity μ hμ hμ1 T A B hB)
        (Real.rpow_nonneg (hn j) _)
  have hcM : ε/B ≤ M^c := (div_le_iff₀ hB₀).2 (hεsum.trans hh)
  refine ⟨j,hj,?_⟩
  have h := Real.rpow_le_rpow (div_nonneg hε.le hB₀.le) hcM (div_nonneg zero_le_one hc.le)
  rw [← Real.rpow_mul (hn j), ← mul_div_assoc,mul_one,div_self hc.ne',Real.rpow_one] at h
  exact h

end Green17
#print axioms Green17.finite_cluster_mass_of_cover
