module
public import Green17.ExteriorPhaseGeometry
public import Green17.FrequentPhaseNet

/-! Many close shortlists on noisy exterior pairs yield frequent
correlation witnesses on a positive mass of retained masks. -/
public section
open scoped BigOperators
open MeasureTheory
namespace Green17
open Classical TernaryRestrictionPairLaw

theorem source_exterior_frequent_phase (ρ B ε : ℝ) (N : ℕ) (hN : 0 < N)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ K q : ℝ, 0 ≤ K ∧ 0 < q ∧
    ∀ (n : ℕ) (η : ℝ) (σ : Fin 3) (f : (Fin n → Fin 3) → ℂ)
      (L : (m : Fin n → Bool) → (Exterior m → Letter) → Fin N → UnitPhaseWord (Fin n) Letter)
      (G : (m : Fin n → Bool) → (Exterior m → Letter) → Prop),
      (∀ m x, G m x → ∀ j, η ≤ phaseSliceScore (fun i => i ∈ maskFinset m)
        (fun _ => ternaryNoiseWeight) f (L m x j).val (maskExteriorWord m x)) →
      ε ≤ (∑ a : Fin n → Source,
        if let o := optionAsRestriction (fun i => outcome (a i))
           let x := fun i => (o.2 i).1
           let y := fun i => (o.2 i).2
           G o.1 x ∧ G o.1 y ∧ ∃ j k,
             maskedPhaseDistance (maskFinset o.1) σ (L o.1 x j).val (L o.1 y k).val ≤ B
        then ∏ i, sourceMass ρ (a i) else 0) →
      ε/(2*(N:ℝ)^2) ≤ ∑ a : Fin n → Bool,
        if ∃ P : UnitPhaseWord (Fin n) Letter,
          q ≤ frequentPhaseMass (maskFinset a) σ (fun _ => ternaryNoiseWeight) f P.val η K
        then bernoulliWordMass (ρ/2) a else 0 := by
  obtain ⟨R,q,hR,hq,H⟩ := source_exterior_cluster ρ (√B) ε N hN hρ hρ1 (Real.sqrt_nonneg _) hε
  refine ⟨R^2,q,sq_nonneg _,hq,?_⟩
  intro n η σ f L G hcorr hmass
  let E := PhaseVector (Fin n × Fin 3)
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let L' (m : Fin n → Bool) (x : Exterior m → Letter) (j : Fin N) : E :=
    projectedPhase σ m (L m x j)
  have heq (m : Fin n → Bool) (x y : Exterior m → Letter) (j k : Fin N) :
      ‖L' m x j - L' m y k‖ ≤ √B ↔
        maskedPhaseDistance (maskFinset m) σ (L m x j).val (L m y k).val ≤ B := by
    rw [Real.le_sqrt (norm_nonneg _) hB, projectedPhase_dist_sq]
  have hmass' : ε ≤ ∑ a : Fin n → Source,
        if let o := optionAsRestriction (fun i => outcome (a i))
           let x := fun i => (o.2 i).1
           let y := fun i => (o.2 i).2
           G o.1 x ∧ G o.1 y ∧ ∃ j k, ‖L' o.1 x j-L' o.1 y k‖ ≤ √B
        then ∏ i, sourceMass ρ (a i) else 0 := by
    simpa only [heq] using hmass
  have hh := H n L' G hmass'
  refine hh.trans ?_
  apply Finset.sum_le_sum
  intro m _
  let P₀ := ∃ x j, G m x ∧ q ≤ ∑ y : Exterior m → Letter,
    if G m y ∧ ∃ k, ‖L' m x j-L' m y k‖ ≤ R then ∏ i, ternaryNoiseWeight (y i) else 0
  let P₁ := ∃ P : UnitPhaseWord (Fin n) Letter,
    q ≤ frequentPhaseMass (maskFinset m) σ (fun _ => ternaryNoiseWeight) f P.val η (R^2)
  have Hp : P₀ → P₁ := by
    rintro ⟨x,j,hx,hnear⟩
    refine ⟨L m x j,hnear.trans ?_⟩
    let u := maskExteriorWord (S := Letter) m
    have hRe :
        (∑ y : Exterior m → Letter, if G m y ∧ ∃ k, ‖L' m x j-L' m y k‖ ≤ R
            then ∏ i, ternaryNoiseWeight (y i) else 0) =
          ∑ z : {i : Fin n // i ∉ maskFinset m} → Letter,
            if G m (u.symm z) ∧ ∃ k, ‖L' m x j-L' m (u.symm z) k‖ ≤ R
            then ∏ i, ternaryNoiseWeight (z i) else 0 := by
      refine Fintype.sum_equiv u _ _ ?_
      intro y
      rw [Equiv.symm_apply_apply]
      refine @ite_congr _ _ _ _ _ _ _ _ _ rfl ?_ (fun _ => rfl)
      intro _
      exact Fintype.prod_equiv (maskExteriorIndices m).symm _ _ (fun i => rfl)
    rw [hRe]
    unfold frequentPhaseMass
    apply Finset.sum_le_sum
    intro z _
    by_cases hz : G m (u.symm z) ∧ ∃ k, ‖L' m x j-L' m (u.symm z) k‖ ≤ R
    · obtain ⟨hG,k,hk⟩ := hz
      have hc := hcorr m (u.symm z) hG k
      have hdist := pow_le_pow_left₀ (norm_nonneg _) hk 2
      rw [projectedPhase_dist_sq] at hdist
      have hh' : ∃ Q : UnitPhaseWord (Fin n) Letter,
          η ≤ phaseSliceScore (fun i => i ∈ maskFinset m) (fun _ => ternaryNoiseWeight) f Q.val z ∧
            maskedPhaseDistance (maskFinset m) σ (L m x j).val Q.val ≤ R^2 := by
        refine ⟨L m (u.symm z) k, ?_, hdist⟩
        exact (u.apply_symm_apply z) ▸ hc
      rw [ite_eq_left (show G m (u.symm z) ∧ ∃ k, ‖L' m x j-L' m (u.symm z) k‖ ≤ R
        from ⟨hG,k,hk⟩),ite_eq_left hh']
    · rw [ite_eq_right hz]
      split
      · exact Finset.prod_nonneg (fun _ _ => by norm_num [ternaryNoiseWeight])
      · exact le_rfl
  by_cases h : P₀
  · rw [ite_eq_left h,ite_eq_left (Hp h)]
  · rw [ite_eq_right h]
    split
    · exact bernoulliWordMass_nonneg _ (by positivity) (by linarith) m
    · exact le_rfl

#print axioms source_exterior_frequent_phase
end Green17
