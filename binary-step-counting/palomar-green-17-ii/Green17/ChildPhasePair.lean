module
public import Green17.SectionPhaseLists
public import Mathlib.Analysis.Complex.Norm

/-! Local phase agreement on two independently extended child sections. -/
public section
open scoped BigOperators
namespace Green17
open Classical
variable {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]

omit [Fintype I] [DecidableEq I] in
theorem maskedPhaseDistance_symm (m : Finset I) (σ : S) (P Q : I → S → ℂ) :
    maskedPhaseDistance m σ P Q = maskedPhaseDistance m σ Q P := by
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro a _
  rw [norm_sub_rev]

omit [Fintype I] [DecidableEq I] in
theorem maskedPhaseDistance_triangle (m : Finset I) (σ : S) (P Q R : I → S → ℂ) :
    maskedPhaseDistance m σ P Q ≤
      2*(maskedPhaseDistance m σ P R + maskedPhaseDistance m σ Q R) := by
  simp only [maskedPhaseDistance, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro a _
  let x := canonicalPhase σ (P i) a
  let y := canonicalPhase σ (Q i) a
  let z := canonicalPhase σ (R i) a
  change ‖x-y‖^2 ≤ 2*(‖x-z‖^2+‖y-z‖^2)
  have h : ‖x-y‖ ≤ ‖x-z‖+‖y-z‖ := by
    rw [show x-y=(x-z)+(z-y) by ring, norm_sub_rev y z]
    exact norm_add_le _ _
  have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖x-z‖-‖y-z‖)]

omit [Fintype I] [DecidableEq I] in
theorem maskedPhaseDistance_nonneg (m : Finset I) (σ : S) (P Q : I → S → ℂ) :
    0 ≤ maskedPhaseDistance m σ P Q :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Given one successful parent restriction, two fresh exterior extensions
of any common child admit close shortlist candidates with mass (ε/2)^2. -/
theorem child_phase_pair_mass
    (m k : Finset I) (hkm : k ⊆ m) (σ : S)
    (w : I → S → ℝ) (f : (I → S) → ℂ) (P : UnitPhaseWord I S)
    (a : {i : I // i ∉ m} → S) (ε T : ℝ)
    (L : ({i : I // i ∉ k} → S) → Finset (UnitPhaseWord I S))
    (hε : 0 ≤ ε) (hw : ∀ i s, 0 ≤ w i s) (hw1 : ∀ i, ∑ s, w i s = 1)
    (hf : ∀ x, ‖f x‖ ≤ 1)
    (hP : ε ≤ phaseSliceScore (fun i => i ∈ m) w f P.val a)
    (hL : ∀ z, ε/2 ≤ phaseSliceScore (fun i => i ∈ k) w f P.val z →
      ∃ Q ∈ L z, maskedPhaseDistance k σ P.val Q.val ≤ T) :
    letI : Fintype ↥m := Subtype.fintype (fun i : I => i ∈ m)
    let B := {i : ↥m // i.val ∉ k} → S
    let W (b : B) := ∏ i, w i.val.val (b i)
    let Z (b : B) := maskComposeOutside (fun i => i ∈ m) (fun i => i ∈ k) a b
    (ε/2)^2 ≤ ∑ b : B, ∑ c : B, if ∃ Q ∈ L (Z b), ∃ R ∈ L (Z c),
      maskedPhaseDistance k σ Q.val R.val ≤ 4*T then W b * W c else 0 := by
  let M := ↥m
  let : Fintype M := Subtype.fintype (fun i : I => i ∈ m)
  let B := {i : M // i.val ∉ k} → S
  let W (b : B) := ∏ i, w i.val.val (b i)
  let Z (b : B) := maskComposeOutside (fun i => i ∈ m) (fun i => i ∈ k) a b
  let E (b : B) := ε/2 ≤ phaseSliceScore (fun i => i ∈ k) w f P.val (Z b)
  let V (b : B) := if E b then W b else 0
  have hw₀ (b : B) : 0 ≤ W b := Finset.prod_nonneg fun i _ => hw i.val.val (b i)
  have hh : ε/2 ≤ ∑ b : B, V b := nested_phase_persistence m k hkm w f P.val a ε hε hw hw1 hf P.property hP
  have hm := pow_le_pow_left₀ (show 0 ≤ ε/2 by positivity) hh 2
  change (ε/2)^2 ≤ ∑ b : B, ∑ c : B, if ∃ Q ∈ L (Z b), ∃ R ∈ L (Z c),
      maskedPhaseDistance k σ Q.val R.val ≤ 4*T then W b * W c else 0
  apply hm.trans
  rw [pow_two, Finset.sum_mul_sum]
  apply Finset.sum_le_sum
  intro b _
  apply Finset.sum_le_sum
  intro c _
  by_cases heb : E b <;> by_cases hec : E c
  · obtain ⟨Q,hQ,hQP⟩ := hL (Z b) heb
    obtain ⟨R,hR,hRP⟩ := hL (Z c) hec
    have hD := maskedPhaseDistance_triangle k σ Q.val R.val P.val
    rw [maskedPhaseDistance_symm k σ Q.val P.val, maskedPhaseDistance_symm k σ R.val P.val] at hD
    have H : maskedPhaseDistance k σ Q.val R.val ≤ 4*T := by linarith
    rw [ite_eq_left (show ∃ Q ∈ L (Z b), ∃ R ∈ L (Z c), maskedPhaseDistance k σ Q.val R.val ≤ 4*T
      from ⟨Q,hQ,R,hR,H⟩)]
    simp [V,heb,hec]
  · simp only [V,hec,ite_false,mul_zero]
    split
    · exact mul_nonneg (hw₀ b) (hw₀ c)
    · exact le_rfl
  · simp only [V,heb,ite_false,zero_mul]
    split
    · exact mul_nonneg (hw₀ b) (hw₀ c)
    · exact le_rfl
  · simp only [V,heb,ite_false,zero_mul]
    split
    · exact mul_nonneg (hw₀ b) (hw₀ c)
    · exact le_rfl

#print axioms child_phase_pair_mass
end Green17
