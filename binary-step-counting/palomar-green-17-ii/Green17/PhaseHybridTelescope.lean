module
public import Green17.PhaseHybridReindex

public section
open MeasureTheory
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17

variable {n : ℕ}

/-- Replace any one coordinate of the actual correlated hybrid phase. -/
theorem jointHybrid_replace_one (L R : Fin (n+1) → Bool) (i : Fin (n+1))
    (hL : L i = false) (hR : R i = true)
    (hs : ∀ k, k ≠ i → L k = R k)
    (c : Fin 3 → (Fin (n+1) → Fin 3) → ℝ) (d : ℕ)
    (hc : ∀ j k, d < varyingDegree k → c j k = 0) :
    ‖jointHybridPhaseValue L c - jointHybridPhaseValue R c‖ ≤
      (216*36^(2*d):ℝ) *
        ∑ j, modeInfluence (c j) i * Real.sqrt (modeInfluence (c j) i) := by
  let τ := Equiv.swap (0 : Fin (n+1)) i
  have ht : τ 0 = i := Equiv.swap_apply_left _ _
  have hout (k : Fin n) : τ k.succ ≠ i := by
    intro h
    exact (Fin.succ_ne_zero k) (τ.injective (h.trans ht.symm))
  let r : Fin n → Bool := fun k => L (τ k.succ)
  have hl : L ∘ τ = headHybridFlags false r := by
    funext k
    refine Fin.cases ?_ (fun k => ?_) k
    · change L (τ 0) = false
      rw [ht, hL]
    · rfl
  have hr : R ∘ τ = headHybridFlags true r := by
    funext k
    refine Fin.cases ?_ (fun k => ?_) k
    · change R (τ 0) = true
      rw [ht, hR]
    · exact (hs _ (hout k)).symm
  have hh := jointHybrid_replace_head r (fun j => reindexPhaseCoefficients τ (c j)) d
    (fun j k hk => hc j (k ∘ τ.symm) (by rwa [varyingDegree_phasePerm]))
  rw [← hl, ← hr, jointHybridPhaseValue_phasePerm, jointHybridPhaseValue_phasePerm] at hh
  have hI (j : Fin 3) : modeInfluence (reindexPhaseCoefficients τ (c j)) 0 = modeInfluence (c j) i := by
    rw [modeInfluence_phasePerm, ht]
  simpa only [hI] using hh

@[expose] def hybridPrefixFlags (m p : ℕ) (i : Fin m) : Bool :=
  decide (i.val < p)

/-- Finite-dimensional replacement theorem for the actual joint ternary and
Gaussian phase laws. The bound is uniform in dimension at any fixed degree. -/
theorem jointHybrid_replace_all
    (c : Fin 3 → (Fin (n+1) → Fin 3) → ℝ) (d : ℕ)
    (hc : ∀ j k, d < varyingDegree k → c j k = 0) :
    ‖jointHybridPhaseValue (fun _ => true) c - jointHybridPhaseValue (fun _ => false) c‖ ≤
      (216*36^(2*d):ℝ) *
        ∑ i, ∑ j, modeInfluence (c j) i * Real.sqrt (modeInfluence (c j) i) := by
  let F (p : ℕ) := jointHybridPhaseValue (hybridPrefixFlags (n+1) p) c
  let C : ℝ := 216*36^(2*d)
  let E : Fin (n+1) → ℝ := fun i => ∑ j, modeInfluence (c j) i * Real.sqrt (modeInfluence (c j) i)
  let Err (p : ℕ) := if h : p < n+1 then C * E ⟨p,h⟩ else 0
  have hh (p : ℕ) (hp : p < n+1) : ‖F (p+1) - F p‖ ≤ Err p := by
    let i : Fin (n+1) := ⟨p,hp⟩
    have h0 : hybridPrefixFlags (n+1) p i = false := by simp [hybridPrefixFlags,i]
    have h1 : hybridPrefixFlags (n+1) (p+1) i = true := by simp [hybridPrefixFlags,i]
    have hsame (k : Fin (n+1)) (hk : k ≠ i) :
        hybridPrefixFlags (n+1) p k = hybridPrefixFlags (n+1) (p+1) k := by
      have hkn : k.val ≠ p := fun h => hk (Fin.ext h)
      have he : (k.val < p) ↔ (k.val < p+1) := by omega
      simp only [hybridPrefixFlags, he]
    have hv := jointHybrid_replace_one (hybridPrefixFlags (n+1) p)
      (hybridPrefixFlags (n+1) (p+1)) i h0 h1 hsame c d hc
    rw [show Err p = C*E i from dif_pos hp, norm_sub_rev]
    exact hv
  have ht := finite_hybrid_telescope F Err (n+1) hh
  have hend0 : hybridPrefixFlags (n+1) 0 = (fun _ => false) := by funext i; simp [hybridPrefixFlags]
  have hend1 : hybridPrefixFlags (n+1) (n+1) = (fun _ => true) := by
    funext i
    simp [hybridPrefixFlags, i.isLt]
  have hsum : (∑ p ∈ Finset.range (n+1), Err p) = C * ∑ i, E i := by
    rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact dif_pos i.isLt
  rw [hsum] at ht
  simpa only [F,hend0,hend1,C,E] using ht

#print axioms jointHybrid_replace_all
end Green17.PhaseHaar
