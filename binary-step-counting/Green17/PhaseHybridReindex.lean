module
public import Green17.PhaseHybridHeadReplace

public section
open MeasureTheory
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17

variable {n : ℕ}

@[expose] def reindexPhaseCoefficients {m : ℕ} (τ : Equiv.Perm (Fin m))
    (c : (Fin m → Fin 3) → ℝ) (k : Fin m → Fin 3) : ℝ :=
  c (k ∘ τ.symm)

theorem varyingDegree_phasePerm {m : ℕ} (τ : Equiv.Perm (Fin m)) (k : Fin m → Fin 3) :
    varyingDegree (k ∘ τ) = varyingDegree k := by
  simp only [varyingDegree, Finset.card_eq_sum_ones, Finset.sum_filter, Function.comp_apply]
  exact Fintype.sum_equiv τ _ _ (fun _ => rfl)

theorem modeInfluence_phasePerm {m : ℕ} (τ : Equiv.Perm (Fin m))
    (c : (Fin m → Fin 3) → ℝ) (i : Fin m) :
    modeInfluence (reindexPhaseCoefficients τ c) i = modeInfluence c (τ i) := by
  classical
  unfold modeInfluence
  apply Fintype.sum_equiv (Equiv.arrowCongr τ (Equiv.refl (Fin 3))) _ _
  intro k
  simp [reindexPhaseCoefficients, Function.comp_apply, Equiv.arrowCongr]

theorem jointHybridPolynomial_phasePerm {m : ℕ}
    (b : Fin m → Bool) (τ : Equiv.Perm (Fin m)) (j : Fin 3)
    (c : (Fin m → Fin 3) → ℝ) (x : ∀ i, JointHybridBlock (b (τ i))) :
    jointHybridPolynomial (b ∘ τ) j (reindexPhaseCoefficients τ c) x =
      jointHybridPolynomial b j c
        (MeasurableEquiv.piCongrLeft (fun i => JointHybridBlock (b i)) τ x) := by
  classical
  unfold jointHybridPolynomial hybridRowPolynomial
  let e := MeasurableEquiv.piCongrLeft (fun i => JointHybridBlock (b i)) τ
  apply Fintype.sum_equiv (Equiv.arrowCongr τ (Equiv.refl (Fin 3))) _ _
  intro k
  change c (k ∘ τ.symm) * (∏ i, roleHybridSiteMode (b (τ i)) (k i)
      (jointHybridRole (b (τ i)) j (x i))) =
    c (k ∘ τ.symm) * (∏ i, roleHybridSiteMode (b i) ((k ∘ τ.symm) i)
      (jointHybridRole (b i) j (e x i)))
  congr 1
  apply Fintype.prod_equiv τ _ _
  intro i
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  change roleHybridSiteMode (b (τ i)) (k i) (jointHybridRole (b (τ i)) j (x i)) =
    roleHybridSiteMode (b (τ i)) (k i) (jointHybridRole (b (τ i)) j (e x (τ i)))
  have hE : e x (τ i) = x i :=
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun t => JointHybridBlock (b t)) τ x i
  exact congrArg (fun y => roleHybridSiteMode (b (τ i)) (k i)
    (jointHybridRole (b (τ i)) j y)) hE.symm

theorem jointHybridPhaseValue_phasePerm (b : Fin (n+1) → Bool)
    (τ : Equiv.Perm (Fin (n+1))) (c : Fin 3 → (Fin (n+1) → Fin 3) → ℝ) :
    jointHybridPhaseValue (b ∘ τ) (fun j => reindexPhaseCoefficients τ (c j)) =
      jointHybridPhaseValue b c := by
  let e := MeasurableEquiv.piCongrLeft (fun i => JointHybridBlock (b i)) τ
  have h : MeasurePreserving e (jointHybridLaw (b ∘ τ)) (jointHybridLaw b) :=
    measurePreserving_piCongrLeft (fun i => jointHybridBlockMeasure (b i)) τ
  unfold jointHybridPhaseValue
  calc
    _ = ∫ x, jointHybridTestPhase b c (e x) ∂jointHybridLaw (b ∘ τ) := by
      apply integral_congr_ae
      filter_upwards with x
      unfold jointHybridTestPhase
      congr 1
      exact Finset.sum_congr rfl (fun j _ => jointHybridPolynomial_phasePerm b τ j (c j) x)
    _ = _ := h.integral_comp' _

#print axioms jointHybridPhaseValue_phasePerm
end Green17.PhaseHaar
