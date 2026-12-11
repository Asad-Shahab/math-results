module
public import Green17.TernaryRestrictionPairLaw
public import Green17.TernaryGoodCenter

/-! Reindex the conditional exterior noise law to the dimension-specific
ternary cube without changing either endpoint predicate. -/
public section
open scoped BigOperators
namespace Green17
namespace TernaryRestrictionPairLaw
open Classical

abbrev Exterior {I : Type*} (m : I → Bool) := {i : I // ¬m i = true}

@[expose] noncomputable def exteriorWordToFin {I : Type*} [Fintype I] (m : I → Bool) :
    (Exterior m → Letter) ≃ (Fin (Fintype.card (Exterior m)) → Letter) :=
  wordReindex (Fintype.equivFin (Exterior m))

theorem exteriorPairMass_reindex {I : Type*} [Fintype I]
    (ρ : ℝ) (m : I → Bool) (x y : Exterior m → Letter) :
    ((∏ i, ternaryNoiseWeight (x i)) *
      ∏ i, ternaryNoiseKernel (noiseKeep ρ) (x i) (y i)) =
      ternaryWordPairMass (noiseKeep ρ) (exteriorWordToFin m x,exteriorWordToFin m y) := by
  let e := Fintype.equivFin (Exterior m)
  unfold ternaryWordPairMass tensorWordMass tensorWordNoise
  congr 1
  · apply Fintype.prod_equiv e
    intro i
    change ternaryNoiseWeight (x i) = ternaryNoiseWeight (x (e.symm (e i)))
    rw [e.symm_apply_apply]
  · apply Fintype.prod_equiv e
    intro i
    change ternaryNoiseKernel (noiseKeep ρ) (x i) (y i) =
      ternaryNoiseKernel (noiseKeep ρ) (x (e.symm (e i))) (y (e.symm (e i)))
    rw [e.symm_apply_apply]

theorem exteriorPair_expectation_reindex {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : ℝ) (m : I → Bool) (F : (Exterior m → Letter) × (Exterior m → Letter) → ℝ) :
    (∑ x : Exterior m → Letter, ∑ y : Exterior m → Letter,
      ((∏ i, ternaryNoiseWeight (x i)) *
        ∏ i, ternaryNoiseKernel (noiseKeep ρ) (x i) (y i)) * F (x,y)) =
      ∑ q, ternaryWordPairMass (noiseKeep ρ) q *
        F ((exteriorWordToFin m).symm q.1,(exteriorWordToFin m).symm q.2) := by
  rw [← Fintype.sum_prod_type (fun q : (Exterior m → Letter) × (Exterior m → Letter) =>
    ((∏ i, ternaryNoiseWeight (q.1 i)) *
      ∏ i, ternaryNoiseKernel (noiseKeep ρ) (q.1 i) (q.2 i))*F q)]
  apply Fintype.sum_equiv ((exteriorWordToFin m).prodCongr (exteriorWordToFin m))
  intro q
  change _ = ternaryWordPairMass (noiseKeep ρ) (exteriorWordToFin m q.1,exteriorWordToFin m q.2) *
    F ((exteriorWordToFin m).symm (exteriorWordToFin m q.1),
      (exteriorWordToFin m).symm (exteriorWordToFin m q.2))
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,exteriorPairMass_reindex]

/-- Source events may depend arbitrarily on the mask and both exterior words;
after conditioning on the mask, they are exactly ternary pair events. -/
theorem sourceWord_finExterior_event {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (E : (m : I → Bool) → (Exterior m → Letter) → (Exterior m → Letter) → Prop) :
    (∑ a : I → Source,
      if let o := optionAsRestriction (fun i => outcome (a i))
         E o.1 (fun i => (o.2 i).1) (fun i => (o.2 i).2)
      then ∏ i, sourceMass ρ (a i) else 0) =
      ∑ m : I → Bool, bernoulliWordMass (ρ/2) m *
        finitePairEventMass (ternaryWordPairMass (noiseKeep ρ))
          (fun q => E m ((exteriorWordToFin m).symm q.1) ((exteriorWordToFin m).symm q.2)) := by
  let F (o : BernoulliRestriction I (Letter × Letter)) : ℝ :=
    if E o.1 (fun i => (o.2 i).1) (fun i => (o.2 i).2) then 1 else 0
  have hs := sourceWord_split_expectation ρ hρ hρ1 F
  calc
    _ = ∑ a : I → Source, (∏ i, sourceMass ρ (a i)) *
          F (optionAsRestriction (fun i => outcome (a i))) := by
      apply Finset.sum_congr rfl
      intro a _
      dsimp [F]
      split <;> simp
    _ = _ := by
      rw [hs]
      apply Finset.sum_congr rfl
      intro m _
      have he := exteriorPair_expectation_reindex ρ m
        (fun xy => if E m xy.1 xy.2 then (1:ℝ) else 0)
      congr 1
      refine he.trans ?_
      unfold finitePairEventMass
      apply Finset.sum_congr rfl
      intro q _
      split <;> simp

end TernaryRestrictionPairLaw
end Green17
