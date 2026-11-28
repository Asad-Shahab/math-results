module
public import Green17.QualitativeDirectProduct
public import Green17.FairChildListSelection
public import Green17.ChildPhasePair

/-! The phase-valued output of the direct product test. -/
public section
open scoped BigOperators
namespace Green17
open Classical FairChildMaskLaw

abbrev PhaseVector (S : Type*) := PiLp 2 (fun _ : S => ℂ)

@[expose] noncomputable def canonicalVector {I S : Type*} (σ : S)
    (P : UnitPhaseWord I S) (i : I) : PhaseVector S :=
  WithLp.toLp 2 (canonicalPhase σ (P.val i))

theorem canonicalVector_dist_sq {I S : Type*} [Fintype S]
    (σ : S) (P Q : UnitPhaseWord I S) (i : I) :
    ‖canonicalVector σ P i - canonicalVector σ Q i‖^2 =
      ∑ a : S, ‖canonicalPhase σ (P.val i) a - canonicalPhase σ (Q.val i) a‖^2 := by
  exact PiLp.norm_sq_eq_of_L2 (fun _ : S => ℂ) _

theorem canonicalVector_dist_bound {I S : Type*} [Fintype S]
    (σ : S) (P Q : UnitPhaseWord I S) (i : I) :
    ‖canonicalVector σ P i - canonicalVector σ Q i‖^2 ≤ 4*(Fintype.card S:ℝ) := by
  rw [canonicalVector_dist_sq]
  calc
    _ ≤ ∑ _ : S, (4:ℝ) := by
      apply Finset.sum_le_sum
      intro a _
      have h := norm_sub_le (canonicalPhase σ (P.val i) a) (canonicalPhase σ (Q.val i) a)
      rw [canonicalPhase_norm σ _ (P.property i),canonicalPhase_norm σ _ (Q.property i)] at h
      have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
      norm_num at hh
      exact hh
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

@[expose] noncomputable def maskFinset {I : Type*} [Fintype I] (a : I → Bool) : Finset I :=
  Finset.univ.filter (fun i => a i = true)

theorem maskFinset_subset_of_child {n : ℕ} {p a : Fin n → Bool} (h : childOf p a) :
    maskFinset a ⊆ maskFinset p := by
  intro i hi
  simp only [maskFinset,Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
  exact h i hi

/-- The abstract parent witnesses are approximated on every child by a
bounded list of unit phases; then one global canonical phase is close to
a chosen valid witness on a nonnegligible mass of children. -/
theorem global_phase_choice_of_parent_lists {S : Type} [Fintype S]
    (σ : S) (N : ℕ) (hN : 0 < N) (r ε D : ℝ)
    (hr : 0 < r) (hr1 : r < 1) (hε : 0 < ε) (hD : 0 ≤ D) :
    ∃ C δ : ℝ, 0 < δ ∧
    ∀ (n : ℕ)
      (GoodParent GoodChild : (Fin n → Bool) → Prop)
      (L : (Fin n → Bool) → Fin N → UnitPhaseWord (Fin n) S),
      (ε ≤ ∑ p : Fin n → Bool, if GoodParent p then bernoulliWordMass r p else 0) →
      (∀ p, GoodParent p → ∃ P : UnitPhaseWord (Fin n) S,
        ∀ a, childOf p a → GoodChild a ∧ ∃ j, maskedPhaseDistance (maskFinset a) σ P.val (L a j).val ≤ D) →
      ∃ G : UnitPhaseWord (Fin n) S,
        (∀ i, G.val i σ = 1) ∧ δ ≤ ∑ a : Fin n → Bool,
          if GoodChild a ∧ (∃ j, maskedPhaseDistance (maskFinset a) σ G.val (L a j).val ≤ C)
          then bernoulliWordMass (childBias r) a else 0 := by
  have hpar := childParameters r hr hr1
  have he : 0 < ε/(N:ℝ)^2 := div_pos hε (by exact_mod_cast pow_pos hN 2)
  obtain ⟨C,δ,hδ,H⟩ := qualitative_direct_product_of_noisy_on
    (childBias r) (childNoise r) (4*(Fintype.card S:ℝ)) (4*D) (ε/(N:ℝ)^2)
    hpar.1 hpar.2.1 hpar.2.2.1.le hpar.2.2.2 (by positivity) (by positivity) he
  refine ⟨C,δ,hδ,?_⟩
  intro n GoodParent GoodChild L hParent hW
  let Compat (a b : Fin n → Bool) (i j : Fin N) :=
    maskedPhaseDistance (maskFinset a ∩ maskFinset b) σ (L a i).val (L b j).val ≤ 4*D
  obtain ⟨pick,hpick⟩ := exists_fairChildListSelection n N hN r ε hr hr1 GoodParent GoodChild Compat hParent
    (fun p a hp ha => by
      obtain ⟨P,hP⟩ := hW p hp
      exact (hP a ha).1)
    (fun a _ i => by
      have h : maskedPhaseDistance (maskFinset a ∩ maskFinset a) σ (L a i).val (L a i).val = 0 := by
        simp [maskedPhaseDistance]
      change maskedPhaseDistance (maskFinset a ∩ maskFinset a) σ (L a i).val (L a i).val ≤ 4*D
      rw [h]
      positivity)
    (fun p a b hp ha hb => by
      obtain ⟨P,hP⟩ := hW p hp
      obtain ⟨_,i,hi⟩ := hP a ha
      obtain ⟨_,j,hj⟩ := hP b hb
      refine ⟨i,j,?_⟩
      have H₀ := maskedPhaseDistance_triangle (maskFinset a ∩ maskFinset b) σ (L a i).val (L b j).val P.val
      rw [maskedPhaseDistance_symm _ σ (L a i).val P.val,
        maskedPhaseDistance_symm _ σ (L b j).val P.val] at H₀
      have h₁ := (maskedPhaseDistance_mono (Finset.inter_subset_left (s₁ := maskFinset a) (s₂ := maskFinset b))
        σ P.val (L a i).val).trans hi
      have h₂ := (maskedPhaseDistance_mono (Finset.inter_subset_right (s₁ := maskFinset a) (s₂ := maskFinset b))
        σ P.val (L b j).val).trans hj
      exact H₀.trans (by linarith))
  let F (a : Fin n → Bool) := canonicalVector σ (L a (pick a))
  have heq (a b : Fin n → Bool) :
      (∑ i, if a i = true ∧ b i = true then ‖F a i-F b i‖^2 else 0) =
        maskedPhaseDistance (maskFinset a ∩ maskFinset b) σ (L a (pick a)).val (L b (pick b)).val := by
    unfold maskedPhaseDistance
    simp_rw [F, canonicalVector_dist_sq]
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp [maskFinset]
  have hnear := show ε/(N:ℝ)^2 ≤ finitePairEventMass
      (biasedWordPairMass (childBias r) (childNoise r))
      (fun q => GoodChild q.1 ∧ GoodChild q.2 ∧
        (∑ i, if q.1 i = true ∧ q.2 i = true then ‖F q.1 i-F q.2 i‖^2 else 0) ≤ 4*D) from by
    simpa only [heq,Compat] using hpick
  obtain ⟨g,hg,hgMass⟩ := H n F GoodChild
    (fun i a b => canonicalVector_dist_bound σ _ _ i) hnear
  let G (i : Fin n) (s : S) := (WithLp.ofLp (g i)) s
  have hG (i : Fin n) (s : S) : ‖G i s‖ = 1 := by
    obtain ⟨a,ha⟩ := hg i
    simp only [G,ha,F,canonicalVector,WithLp.ofLp_toLp]
    exact canonicalPhase_norm σ _ ((L a (pick a)).property i) s
  have hc (i : Fin n) : G i σ = 1 := by
    obtain ⟨a,ha⟩ := hg i
    simp only [G,ha,F,canonicalVector,WithLp.ofLp_toLp]
    exact canonicalPhase_reference σ _ ((L a (pick a)).property i σ)
  refine ⟨⟨G,hG⟩,hc,hgMass.trans ?_⟩
  apply Finset.sum_le_sum
  intro a _
  change (if GoodChild a ∧ (∑ i ∈ maskFinset a, ‖g i-F a i‖^2) ≤ C
    then bernoulliWordMass (childBias r) a else 0) ≤
    (if GoodChild a ∧ (∃ j, maskedPhaseDistance (maskFinset a) σ G (L a j).val ≤ C)
    then bernoulliWordMass (childBias r) a else 0)
  by_cases ha : GoodChild a ∧ (∑ i ∈ maskFinset a, ‖g i-F a i‖^2) ≤ C
  · have heq' : maskedPhaseDistance (maskFinset a) σ G (L a (pick a)).val =
        ∑ i ∈ maskFinset a, ‖g i-F a i‖^2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [PiLp.norm_sq_eq_of_L2]
      apply Finset.sum_congr rfl
      intro s _
      simp [G,F,canonicalVector,canonicalPhase,hc]
    have hwit : GoodChild a ∧ (∃ j, maskedPhaseDistance (maskFinset a) σ G (L a j).val ≤ C) :=
      ⟨ha.1,pick a,heq'.trans_le ha.2⟩
    rw [ite_eq_left ha,ite_eq_left hwit]
  · rw [ite_eq_right ha]
    split
    · exact bernoulliWordMass_nonneg _ hpar.1.le hpar.2.1.le a
    · exact le_rfl

#print axioms global_phase_choice_of_parent_lists
end Green17
