module
public import Green17.OrderedFeatureArrays

public section
open scoped BigOperators
namespace Green17.PhaseHaar

variable (N : ℕ → ℕ)
variable (c : ℕ → ∀ i, (Fin (N i) → Fin 3) → ℝ) (d : ℕ → ℕ) (R : ℕ → ℝ)

@[expose] def orderedFeature (e : ∀ i, Equiv.Perm (Fin (N i))) (r i : ℕ) :
    (Fin (N i) → Fin 3) → ℝ := reindexPhaseCoefficients (e i) (c r i)

@[expose] def featureInfluenceBudget (r : ℕ) : ℝ := (d r : ℝ) * (R r)^2

theorem exists_orderedFeatures
    (hd : ∀ r i w, d r < siteModeDegree w → c r i w = 0)
    (hR : ∀ r i, (∑ w, (c r i w)^2) ≤ (R r)^2) :
    ∃ e : ∀ i, Equiv.Perm (Fin (N i)),
      (∀ r i w, d r < siteModeDegree w → orderedFeature N c e r i w = 0) ∧
      (∀ r i, (∑ w, (orderedFeature N c e r i w)^2) ≤ (R r)^2) ∧
      (∀ r i m (s : Fin (N i)), r < i → m ≤ s.val →
        modeInfluence (orderedFeature N c e r i) s ≤
          (influenceWeight (featureInfluenceBudget d R) r)⁻¹/(m+1 : ℝ)) := by
  have hB : ∀ r, 0 ≤ featureInfluenceBudget d R r := by
    intro r; unfold featureInfluenceBudget; positivity
  have hBudget (i r : ℕ) :
      (∑ s, modeInfluence (c r i) s) ≤ featureInfluenceBudget d R r := by
    apply (sum_modeInfluence_le (c r i) (d r) (fun w h => hd r i w (by
      simpa only [siteModeDegree_eq_varyingDegree] using h))).trans
    exact mul_le_mul_of_nonneg_left (hR r i) (by positivity)
  obtain ⟨e,he⟩ := exists_countableInfluenceOrder N (fun i r => modeInfluence (c r i))
    (featureInfluenceBudget d R) hB (fun i r s => modeInfluence_nonneg _ _) hBudget
  refine ⟨e,?_,?_,?_⟩
  · intro r i w hw
    unfold orderedFeature reindexPhaseCoefficients
    apply hd
    simpa only [siteModeDegree_eq_varyingDegree,varyingDegree_phasePerm] using hw
  · intro r i
    unfold orderedFeature
    rw [reindexPhaseCoefficients_energy]
    exact hR r i
  · intro r i m s hr hs
    unfold orderedFeature
    rw [modeInfluence_phasePerm]
    let a := influenceWeight (featureInfluenceBudget d R) r
    have ha : 0 < a := influenceWeight_pos _ hB r
    have H := he i r m s hr hs
    calc
      _ ≤ (1/(m+1:ℝ))/a := (le_div_iff₀ ha).2 (by simpa only [a,mul_comm] using H)
      _ = _ := by simp only [a,div_eq_mul_inv,one_mul]; ring

#print axioms exists_orderedFeatures
end Green17.PhaseHaar
