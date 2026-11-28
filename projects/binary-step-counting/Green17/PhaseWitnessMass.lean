module
public import Green17.PhaseWitnessNested
public import Green17.PhaseLocalShortlist
public import Green17.ProductOverlapMonotone

/-! Parent frequent witnesses remain frequent on every fixed child mask. -/
public section
open scoped BigOperators
namespace Green17
open Classical
variable {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]

@[expose] noncomputable def maskedPhaseDistance (m : Finset I) (σ : S)
    (P Q : I → S → ℂ) : ℝ :=
  ∑ i ∈ m, ∑ s, ‖canonicalPhase σ (P i) s-canonicalPhase σ (Q i) s‖^2

theorem maskedPhaseDistance_mono {m k : Finset I} (h : k ⊆ m) (σ : S) (P Q : I → S → ℂ) :
    maskedPhaseDistance k σ P Q ≤ maskedPhaseDistance m σ P Q :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

@[expose] noncomputable def frequentPhaseMass (m : Finset I) (σ : S)
    (w : I → S → ℝ) (f : (I → S) → ℂ) (P : I → S → ℂ) (ε K : ℝ) : ℝ :=
  ∑ a : {i : I // i ∉ m} → S,
    if ∃ Q : UnitPhaseWord I S, ε ≤ phaseSliceScore (fun i => i ∈ m) w f Q.val a ∧
      maskedPhaseDistance m σ P Q.val ≤ K then ∏ i, w i.val (a i) else 0

set_option maxHeartbeats 800000 in
theorem frequentPhaseMass_child (m k : Finset I) (hk : k ⊆ m) (σ : S)
    (w : I → S → ℝ) (f : (I → S) → ℂ) (P : I → S → ℂ) (ε K : ℝ)
    (hε : 0 ≤ ε) (hw : ∀ i s, 0 ≤ w i s) (hw1 : ∀ i, ∑ s, w i s = 1)
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    frequentPhaseMass m σ w f P ε K * (ε/2) ≤ frequentPhaseMass k σ w f P (ε/2) K := by
  let A := {i : I // i ∉ m} → S
  let M := {j : I // j ∈ m}
  let : Fintype M := Subtype.fintype (fun i : I => i ∈ m)
  let B := {i : M // i.val ∉ k} → S
  let Z := {i : I // i ∉ k} → S
  let Pa (a : A) := ∃ Q : UnitPhaseWord I S,
    ε ≤ phaseSliceScore (fun i => i ∈ m) w f Q.val a ∧ maskedPhaseDistance m σ P Q.val ≤ K
  let Pc (z : Z) := ∃ Q : UnitPhaseWord I S,
    ε/2 ≤ phaseSliceScore (fun i => i ∈ k) w f Q.val z ∧ maskedPhaseDistance k σ P Q.val ≤ K
  let c (a : A) (b : B) := maskComposeOutside (fun i => i ∈ m) (fun i => i ∈ k) a b
  let μ (a : A) := ∏ i, w i.val (a i)
  let ν (b : B) := ∏ i, w i.val.val (b i)
  have hμ (a : A) : 0 ≤ μ a := Finset.prod_nonneg fun i _ => hw i.val (a i)
  have hν (b : B) : 0 ≤ ν b := Finset.prod_nonneg fun i _ => hw i.val.val (b i)
  have hcond (a : A) :
      (if Pa a then ε/2 else 0) ≤ ∑ b : B, if Pc (c a b) then ν b else 0 := by
    by_cases h : Pa a
    · obtain ⟨Q,hQ,hD⟩ := h
      rw [ite_eq_left (show Pa a from ⟨Q,hQ,hD⟩)]
      have H := nested_phase_persistence m k hk w f Q.val a ε hε hw hw1 hf Q.property hQ
      refine H.trans (Finset.sum_le_sum ?_)
      intro b _
      by_cases hb : ε/2 ≤ phaseSliceScore (fun i => i ∈ k) w f Q.val (c a b)
      · have hC : Pc (c a b) := ⟨Q,hb,(maskedPhaseDistance_mono hk σ P Q.val).trans hD⟩
        simp [hb,hC,c,ν]
        apply le_of_eq
        apply Finset.prod_congr
        · ext x
          simp
        · intro x _
          rfl
      · simpa only [c,ν,ite_eq_right hb] using
          (show 0 ≤ if Pc (c a b) then ν b else 0 from by split <;> simp [hν])
    · rw [ite_eq_right h]
      exact Finset.sum_nonneg fun b _ => by split <;> simp [hν]
  calc
    _ = ∑ a : A, μ a * (if Pa a then ε/2 else 0) := by
      unfold frequentPhaseMass
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : Pa a <;> simp [Pa,μ] at ha ⊢ <;> simp [ha]
    _ ≤ ∑ a : A, μ a * (∑ b : B, if Pc (c a b) then ν b else 0) :=
      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hcond a) (hμ a)
    _ = _ := by
      have H := maskOutside_sum_compose (fun i => i ∈ m) (fun i => i ∈ k) (fun _ h => hk h)
        w (fun z => if Pc z then (1:ℝ) else 0)
      simp only [mul_ite,mul_one,mul_zero] at H
      unfold frequentPhaseMass
      exact H

#print axioms frequentPhaseMass_child
end Green17
