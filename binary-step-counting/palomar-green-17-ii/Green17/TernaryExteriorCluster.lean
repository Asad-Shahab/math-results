module
public import Green17.TernaryExteriorReindex
public import Green17.FiniteListChoice
public import Green17.BiasedNearPairTransfer

/-! Derandomized local shortlists and clustering across the noisy exterior. -/
public section
open scoped BigOperators
open MeasureTheory
namespace Green17
namespace TernaryRestrictionPairLaw
open Classical

private theorem ite_same_dec {P : Prop} {R : Type*} (d₁ d₂ : Decidable P) (x y : R) :
    @ite R P d₁ x y = @ite R P d₂ x y :=
  congrArg (fun d => @ite R P d x y) (Subsingleton.elim d₁ d₂)

/-- When two noisy exterior assignments often admit close choices from
their respective small lists, many retained masks have an actual good
center with positive uniform-exterior mass of nearby choices. -/
theorem source_exterior_cluster
    (ρ D ε : ℝ) (N : ℕ) (hN : 0 < N) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hD : 0 ≤ D) (hε : 0 < ε) :
    ∃ R δ : ℝ, 0 < R ∧ 0 < δ ∧
    ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E]
      (n : ℕ) (L : (m : Fin n → Bool) → (Exterior m → Letter) → Fin N → E)
      (G : (m : Fin n → Bool) → (Exterior m → Letter) → Prop),
      ε ≤ (∑ a : Fin n → Source,
        if let o := optionAsRestriction (fun i => outcome (a i))
           let x := fun i => (o.2 i).1
           let y := fun i => (o.2 i).2
           G o.1 x ∧ G o.1 y ∧ ∃ j k, ‖L o.1 x j-L o.1 y k‖ ≤ D
        then ∏ i, sourceMass ρ (a i) else 0) →
      ε/(2*(N:ℝ)^2) ≤ ∑ m : Fin n → Bool,
        if ∃ x j, G m x ∧ δ ≤ ∑ y : Exterior m → Letter,
          if G m y ∧ ∃ k, ‖L m x j-L m y k‖ ≤ R
          then ∏ i, ternaryNoiseWeight (y i) else 0
        then bernoulliWordMass (ρ/2) m else 0 := by
  let e := ε/(N:ℝ)^2
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have he : 0 < e := div_pos hε (sq_pos_of_pos hN')
  have hℓ := noiseKeep_mem ρ hρ hρ1
  obtain ⟨R,hR,δ,hδ,H⟩ := qualitative_ternary_family_good_center (noiseKeep ρ) D e hℓ.1.le hℓ.2 he
  refine ⟨R,δ,hR,hδ,?_⟩
  intro E _ _ _ _ _ n L G hmean
  let X := (m : Fin n → Bool) × (Exterior m → Letter)
  let Z := Fin n → Source
  let out (z : Z) := optionAsRestriction (fun i => outcome (z i))
  let x (z : Z) : X := ⟨(out z).1,fun i => ((out z).2 i).1⟩
  let y (z : Z) : X := ⟨(out z).1,fun i => ((out z).2 i).2⟩
  let w (z : Z) : ℝ := ∏ i, sourceMass ρ (z i)
  let C (z : Z) (j k : Fin N) := ‖L (x z).1 (x z).2 j - L (y z).1 (y z).2 k‖ ≤ D
  let A (z : Z) := G (x z).1 (x z).2 ∧ G (y z).1 (y z).2 ∧ ∃ j k, C z j k
  have hw₀ (z : Z) : 0 ≤ w z := by
    apply Finset.prod_nonneg
    intro i _
    unfold sourceMass
    refine mul_nonneg (mul_nonneg ?_ (by norm_num)) ?_
    · cases (z i).1 <;> simp [bernoulliBitMass,hρ.le,hρ1.le]
    · split
      · norm_num [ternaryNoiseWeight]
      · split <;> norm_num [ternaryNoiseWeight]
  obtain ⟨pick,hpick⟩ := FiniteListChoice.exists_choice_average w x y A N hN C hw₀
    (fun z _ h j => by unfold C; rw [h,sub_self,norm_zero]; exact hD) (fun z h => h.2.2)
  have hsuccess : e ≤ ∑ z : Z, if G (x z).1 (x z).2 ∧ G (y z).1 (y z).2 ∧
      C z (pick (x z)) (pick (y z)) then w z else 0 := by
    have hmean' : ε ≤ ∑ z : Z, @ite ℝ (A z) (Classical.propDecidable _) (w z) 0 := by
      apply hmean.trans_eq
      apply Finset.sum_congr rfl
      intro z _
      exact ite_same_dec _ _ _ _
    apply (div_le_div_of_nonneg_right hmean' (sq_nonneg (N:ℝ))).trans (hpick.trans _)
    apply Finset.sum_le_sum
    intro z _
    by_cases hz : A z ∧ C z (pick (x z)) (pick (y z))
    · rw [ite_eq_left hz,ite_eq_left ⟨hz.1.1,hz.1.2.1,hz.2⟩]
    · rw [ite_eq_right hz]
      split
      · exact hw₀ z
      · exact le_rfl
  let F (m : Fin n → Bool) (a : Exterior m → Letter) := L m a (pick ⟨m,a⟩)
  let f (m : Fin n → Bool) (a : Fin (Fintype.card (Exterior m)) → Letter) := F m ((exteriorWordToFin m).symm a)
  let g (m : Fin n → Bool) (a : Fin (Fintype.card (Exterior m)) → Letter) := G m ((exteriorWordToFin m).symm a)
  have hSource := sourceWord_finExterior_event (I := Fin n) ρ hρ hρ1
    (fun m a b => G m a ∧ G m b ∧ ‖F m a - F m b‖ ≤ D)
  have hM : e ≤ ∑ m, bernoulliWordMass (ρ/2) m * ternaryGoodNearMass (noiseKeep ρ) D (f m) (g m) :=
    hsuccess.trans_eq (Eq.trans (by
      apply Finset.sum_congr rfl
      intro z _
      exact ite_same_dec _ _ _ _) hSource)
  have hμ0 : 0 ≤ ρ/2 := by positivity
  have hμ1 : ρ/2 ≤ 1 := by linarith
  obtain ⟨hmass,hball⟩ := H (fun m => Fintype.card (Exterior m)) (bernoulliWordMass (ρ/2)) f g
    (bernoulliWordMass_nonneg _ hμ0 hμ1) (bernoulliWordMass_total _) hM
  have heq : ε/(2*(N:ℝ)^2) = e/2 := by dsimp [e]; ring
  rw [heq]
  apply hmass.trans
  apply Finset.sum_le_sum
  intro m _
  by_cases hm : e/2 ≤ ternaryGoodNearMass (noiseKeep ρ) D (f m) (g m)
  · obtain ⟨a,ha,hma⟩ := hball m hm
    let am := (exteriorWordToFin m).symm a
    have ha' : G m am := ha
    have H' : δ ≤ ∑ y : Exterior m → Letter, if G m y ∧ ∃ k, ‖F m am - L m y k‖ ≤ R
        then ∏ i, ternaryNoiseWeight (y i) else 0 := by
      apply hma.trans
      have Hre : ternaryGoodBallMass R (f m) (g m) a =
          ∑ y : Exterior m → Letter, if G m y ∧ ‖F m am - F m y‖ ≤ R
            then ∏ i, ternaryNoiseWeight (y i) else 0 := by
        unfold ternaryGoodBallMass
        refine Fintype.sum_equiv (exteriorWordToFin m).symm _ _ ?_
        intro b
        let c := (exteriorWordToFin m).symm b
        have hw : tensorWordMass ternaryNoiseWeight b = ∏ i, ternaryNoiseWeight (c i) := by
          unfold tensorWordMass
          exact Fintype.prod_equiv (Fintype.equivFin (Exterior m)).symm _ _ (fun i => by
            simp [ternaryNoiseWeight])
        by_cases hc : G m c ∧ ‖F m am - F m c‖ ≤ R
        · rw [ite_eq_left (show g m b ∧ ‖f m a-f m b‖ ≤ R from hc),
            ite_eq_left (show G m c ∧ ‖F m am-F m c‖ ≤ R from hc),hw]
        · rw [ite_eq_right (show ¬(g m b ∧ ‖f m a-f m b‖ ≤ R) from hc),
            ite_eq_right (show ¬(G m c ∧ ‖F m am-F m c‖ ≤ R) from hc)]
      rw [Hre]
      apply Finset.sum_le_sum
      intro y _
      by_cases hy : G m y ∧ ‖F m am - F m y‖ ≤ R
      · rw [ite_eq_left hy, ite_eq_left
          (show G m y ∧ ∃ k, ‖F m am-L m y k‖ ≤ R from ⟨hy.1,pick ⟨m,y⟩,hy.2⟩)]
      · rw [ite_eq_right hy]
        split
        · exact Finset.prod_nonneg (fun _ _ => by norm_num [ternaryNoiseWeight])
        · exact le_rfl

    rw [ite_eq_left hm]
    exact le_of_eq (ite_eq_left
      (show ∃ x j, G m x ∧ δ ≤ ∑ y : Exterior m → Letter, if G m y ∧ ∃ k, ‖L m x j-L m y k‖ ≤ R
        then ∏ i, ternaryNoiseWeight (y i) else 0 from ⟨am,pick ⟨m,am⟩,ha',H'⟩)).symm
  · rw [ite_eq_right hm]
    split
    · exact bernoulliWordMass_nonneg _ hμ0 hμ1 m
    · exact le_rfl

#print axioms source_exterior_cluster
end TernaryRestrictionPairLaw
end Green17
