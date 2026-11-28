module
public import Green17.PhaseHybridTelescope

public section
open MeasureTheory
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17

variable {n : ℕ}

/-- Change any chosen subset of sites from ternary to Gaussian. The error
charges only those sites; large-influence sites can be protected exactly. -/
theorem jointHybrid_replace_selective (L R : Fin (n+1) → Bool)
    (hmono : ∀ i, L i = true → R i = true)
    (c : Fin 3 → (Fin (n+1) → Fin 3) → ℝ) (d : ℕ)
    (hc : ∀ j k, d < varyingDegree k → c j k = 0) :
    ‖jointHybridPhaseValue R c - jointHybridPhaseValue L c‖ ≤
      (216*36^(2*d):ℝ) * ∑ i,
        if L i = R i then 0 else
          ∑ j, modeInfluence (c j) i * Real.sqrt (modeInfluence (c j) i) := by
  let b (p : ℕ) (i : Fin (n+1)) := if i.val < p then R i else L i
  let F (p : ℕ) := jointHybridPhaseValue (b p) c
  let C : ℝ := 216*36^(2*d)
  let E : Fin (n+1) → ℝ := fun i =>
    if L i = R i then 0 else ∑ j, modeInfluence (c j) i * Real.sqrt (modeInfluence (c j) i)
  let Err (p : ℕ) := if h : p < n+1 then C * E ⟨p,h⟩ else 0
  have hh (p : ℕ) (hp : p < n+1) : ‖F (p+1) - F p‖ ≤ Err p := by
    let i : Fin (n+1) := ⟨p,hp⟩
    have hb0 : b p i = L i := by simp [b,i]
    have hb1 : b (p+1) i = R i := by simp [b,i]
    have hs (k : Fin (n+1)) (hk : k ≠ i) : b p k = b (p+1) k := by
      have hkn : k.val ≠ p := fun h => hk (Fin.ext h)
      have he : (k.val < p) ↔ (k.val < p+1) := by omega
      simp only [b, he]
    rw [show Err p = C*E i from dite_eq_left hp]
    by_cases h : L i = R i
    · have heq : b p = b (p+1) := by
        funext k
        by_cases hki : k = i
        · subst k
          rw [hb0,hb1,h]
        · exact hs k hki
      simp [F,heq,E,h]
    · have hl : L i = false := by
        cases hL : L i
        · rfl
        · exact False.elim (h (hL.trans (hmono i hL).symm))
      have hr : R i = true := by
        cases hR : R i
        · exact False.elim (h (hl.trans hR.symm))
        · rfl
      have hv := jointHybrid_replace_one (b p) (b (p+1)) i (hb0.trans hl)
        (hb1.trans hr) hs c d hc
      rw [norm_sub_rev]
      simpa only [F,C,E,if_neg h] using hv
  have ht := finite_hybrid_telescope F Err (n+1) hh
  have hend0 : b 0 = L := by funext i; simp [b]
  have hend1 : b (n+1) = R := by funext i; simp [b, i.isLt]
  have hsum : (∑ p ∈ Finset.range (n+1), Err p) = C * ∑ i, E i := by
    rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact dite_eq_left i.isLt
  rw [hsum] at ht
  simpa only [F,hend0,hend1,C,E] using ht

/-- A common influence bound on only the changed sites gives the usual
square-root error times degree and the total coefficient energy. -/
theorem jointHybrid_replace_selective_maxInfluence
    (L R : Fin (n+1) → Bool) (hmono : ∀ i, L i = true → R i = true)
    (c : Fin 3 → (Fin (n+1) → Fin 3) → ℝ) (d : ℕ)
    (hc : ∀ j k, d < varyingDegree k → c j k = 0)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hmax : ∀ i, L i ≠ R i → ∀ j, modeInfluence (c j) i ≤ δ) :
    ‖jointHybridPhaseValue R c - jointHybridPhaseValue L c‖ ≤
      (216*36^(2*d):ℝ) * Real.sqrt δ * (d : ℝ) * ∑ j, ∑ k, (c j k)^2 := by
  refine (jointHybrid_replace_selective L R hmono c d hc).trans ?_
  let C : ℝ := 216*36^(2*d)
  let H : Fin (n+1) → ℝ := fun i => ∑ j, modeInfluence (c j) i
  have hC : 0 ≤ C := by positivity
  have hstep (i : Fin (n+1)) :
      (if L i = R i then 0 else
        ∑ j, modeInfluence (c j) i * Real.sqrt (modeInfluence (c j) i)) ≤
      Real.sqrt δ * H i := by
    by_cases h : L i = R i
    · rw [if_pos h]
      exact mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun j _ => modeInfluence_nonneg _ _)
    · rw [if_neg h]
      dsimp [H]
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      rw [mul_comm (Real.sqrt δ)]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hmax i h j)) (modeInfluence_nonneg _ _)
  have hbudget : ∑ i, H i ≤ (d : ℝ) * ∑ j, ∑ k, (c j k)^2 := by
    dsimp [H]
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => sum_modeInfluence_le (c j) d (hc j)
  calc
    _ ≤ C * ∑ i, Real.sqrt δ * H i :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hstep i) hC
    _ = C * (Real.sqrt δ * ∑ i, H i) := by
      exact congrArg (fun t : ℝ => C*t) (Finset.mul_sum Finset.univ H (Real.sqrt δ)).symm
    _ ≤ C * (Real.sqrt δ * ((d : ℝ) * ∑ j, ∑ k, (c j k)^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbudget (Real.sqrt_nonneg _)) hC
    _ = _ := by dsimp [C]; ring

#print axioms jointHybrid_replace_selective_maxInfluence
end Green17.PhaseHaar
