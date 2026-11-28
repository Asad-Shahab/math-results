module
public import Green17.PhaseShortList
public import Green17.PhaseCanonicalDistance
public import Green17.PhaseRestrictionPersistence
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A short list of genuine unit phase products approximates every
correlated unit phase product in canonical coordinate distance. -/
public section
open scoped BigOperators
namespace Green17
open Classical

abbrev UnitPhaseWord (I S : Type*) := {P : I → S → ℂ // ∀ i a, ‖P i a‖ = 1}

theorem phase_canonical_distance_le_of_overlap {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S]
    (η δ : ℝ) (σ : S) (w : I → S → ℝ) (P Q : UnitPhaseWord I S)
    (hη : 0 < η) (hδ : 0 < δ) (hw : ∀ i a, η ≤ w i a) (hw1 : ∀ i, ∑ a, w i a = 1)
    (h : δ ≤ ‖finiteWeightedInner (fun x : I → S => ∏ i, w i (x i))
      (wordProductTest P.val) (wordProductTest Q.val)‖) :
    canonicalPhaseDistanceSq σ P.val Q.val ≤ -Real.log δ / (η^2/4) := by
  have hh := phaseProductOverlap_le_exp_canonicalDistanceSq η σ w P.val Q.val
    hη.le hw hw1 P.property Q.property
  have H : δ ≤ Real.exp (-(η^2/4)*canonicalPhaseDistanceSq σ P.val Q.val) := h.trans hh
  have H' := Real.log_le_log hδ H
  rw [Real.log_exp] at H'
  apply (le_div_iff₀ (by positivity : 0 < η^2/4)).2
  linarith

theorem exists_local_phase_shortlist {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S]
    (η ε δ : ℝ) (σ : S) (w : I → S → ℝ) (f : (I → S) → ℂ)
    (hη : 0 < η) (hε : 0 < ε) (hδ : 0 < δ) (hgap : δ < ε^2)
    (hw : ∀ i a, η ≤ w i a) (hw1 : ∀ i, ∑ a, w i a = 1) (hf : ∀ x, ‖f x‖ ≤ 1) :
    let μ (x : I → S) := ∏ i, w i (x i)
    let cor (Q : UnitPhaseWord I S) := ‖finiteWeightedInner μ f (wordProductTest Q.val)‖
    ∃ L : Finset (UnitPhaseWord I S), (L.card : ℝ) ≤ 1/(ε^2-δ) ∧
      (∀ Q ∈ L, ε ≤ cor Q) ∧
      (∀ P, ε ≤ cor P → ∃ Q ∈ L, canonicalPhaseDistanceSq σ P.val Q.val ≤ -Real.log δ/(η^2/4)) := by
  let μ (x : I → S) := ∏ i, w i (x i)
  have hμ (x : I → S) : 0 ≤ μ x := Finset.prod_nonneg fun i _ => hη.le.trans (hw i (x i))
  have hμ1 : ∑ x, μ x = 1 := wordProductMass_total w hw1
  have hf' : ∑ x, μ x * ‖f x‖^2 ≤ 1 := by
    rw [← hμ1]
    exact Finset.sum_le_sum fun x _ => mul_le_of_le_one_right (hμ x)
      (pow_le_one₀ (norm_nonneg _) (hf x))
  have hu (Q : UnitPhaseWord I S) :
      finiteWeightedInner μ (wordProductTest Q.val) (wordProductTest Q.val) = 1 := by
    rw [finiteWeightedInner_self]
    have hn (x : I → S) : ‖wordProductTest Q.val x‖ = 1 := by
      simp [wordProductTest,norm_prod,Q.property]
    simp only [hn,one_pow,mul_one,hμ1,Complex.ofReal_one]
  obtain ⟨L,hL,hLc,hcov⟩ := weightedCorrelatedShortList μ f
    (fun P : UnitPhaseWord I S => wordProductTest P.val) ε δ hμ hf' hε hδ.le hgap hu
  refine ⟨L,hL,hLc,?_⟩
  intro P hP
  obtain ⟨Q,hQ,ho⟩ := hcov P hP
  exact ⟨Q,hQ,phase_canonical_distance_le_of_overlap η δ σ w P Q hη hδ hw hw1 ho⟩

#print axioms exists_local_phase_shortlist
end Green17
