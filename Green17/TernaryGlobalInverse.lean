module
public import Green17.LatentChildPhasePair
public import Green17.LocalPhaseSourceMass
public import Green17.GlobalFixedPhase

/-! The qualitative BKLM VI local-to-global inverse for the exact ternary
progression law, with unit product modulation and bounded spectral degree. -/
public section
open scoped BigOperators
namespace Green17
open Classical TernaryRestrictionPairLaw PhaseModulatedStability GlobalFixedPhase

private theorem radius_nonneg (η δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    0 ≤ -Real.log δ/(η^2/4) :=
  div_nonneg (neg_nonneg.mpr (Real.log_nonpos hδ.le hδ1)) (by positivity)

private theorem phase_list_parameters (t : ℝ) (ht : 0 < t) :
    ∃ Δ : ℝ, 0 < Δ ∧ Δ < t^2 ∧ Δ ≤ 1 := by
  let Δ := min (1/2 : ℝ) (t^2/2)
  exact ⟨Δ,lt_min (by norm_num) (by positivity),
    (min_le_right _ _).trans_lt (by nlinarith [sq_pos_of_pos ht]),
    (min_le_left _ _).trans (by norm_num)⟩

set_option maxHeartbeats 1400000 in
/-- An actual uniform global inverse (qualitative Theorem 9 for this law)
from exact ternary correlation, not an assumed global-inverse statement. -/
theorem ternary_correlation_global_low_degree (ε : ℝ) (hε : 0 < ε) :
    ∃ d : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ (n : ℕ) (f g h : (Fin n → Fin 3) → ℂ),
        (∀ x, ‖f x‖ ≤ 1) → (∀ x, ‖g x‖ ≤ 1) → (∀ x, ‖h x‖ ≤ 1) →
        ε ≤ ‖tensorCorr ternaryBaseMass g f h‖ →
        ∃ P : UnitPhaseWord (Fin n) (Fin 3), (∀ i, P.val i 0 = 1) ∧
          δ ≤ ∑ k ∈ Finset.univ.filter (fun k => ternaryWordDegree k ≤ d),
            ternaryComplexCoefficientEnergy (modulate f P.val) k := by
  obtain ⟨ρ,τ,μ,hρ,hρ1,hτ,hμ,Hlocal⟩ := ternary_correlation_unitPhaseWitness ε hε
  let t := τ/2
  have ht : 0 < t := by positivity
  obtain ⟨Δ,hΔ,hgap,hΔ1⟩ := phase_list_parameters t ht
  obtain ⟨Δ',hΔ',hgap',hΔ1'⟩ := phase_list_parameters (t/2) (by positivity)
  let η : ℝ := 1/3
  let T := -Real.log Δ/(η^2/4)
  let T' := -Real.log Δ'/(η^2/4)
  have hT : 0 ≤ T := radius_nonneg η Δ hΔ hΔ1
  have hT' : 0 ≤ T' := radius_nonneg η Δ' hΔ' hΔ1'
  let N := ⌈1/(t^2-Δ)⌉₊+1
  let N' := ⌈1/((t/2)^2-Δ')⌉₊+1
  have hN : 0 < N := by omega
  let e := (τ/2)^2*μ
  have he : 0 < e := by positivity
  obtain ⟨K,q,hK,hq,Hsource⟩ := source_exterior_frequent_phase ρ (4*T) e N hN
    hρ hρ1 (by positivity) he
  have hmass : 0 < e/(2*(N:ℝ)^2) := div_pos he (by positivity)
  obtain ⟨d,δ,hδ,Hglobal⟩ := ternary_low_degree_of_frequent_parents (0:Fin 3) N'
    (ρ/2) (e/(2*(N:ℝ)^2)) t q K T' (by positivity) (by linarith) hmass ht hq hK hT'
  refine ⟨d,δ,hδ,?_⟩
  intro n f g h hf hg hh hcor
  let w : Fin n → Fin 3 → ℝ := fun _ => ternaryNoiseWeight
  let U := UnitPhaseWord (Fin n) (Fin 3)
  have hη : 0 < η := by norm_num [η]
  have hw (i : Fin n) (a : Fin 3) : η ≤ w i a := le_rfl
  have hw1 (i : Fin n) : ∑ a, w i a = 1 := by norm_num [w,ternaryNoiseWeight]
  obtain ⟨L,hL⟩ := exists_section_phase_lists η t Δ (0:Fin 3) w f hη ht hΔ hgap hw hw1 hf
  obtain ⟨L',hL'⟩ := exists_section_phase_lists η (t/2) Δ' (0:Fin 3) w f
    hη (by positivity) hΔ' hgap' hw hw1 hf
  have hList' (m : Finset (Fin n)) (z : {i : Fin n // i ∉ m} → Fin 3) :
      ∃ A : Finset U, A.card ≤ N' ∧ ∀ P : U,
        t/2 ≤ phaseSliceScore (fun i => i ∈ m) w f P.val z →
          ∃ Q ∈ A, maskedPhaseDistance m 0 P.val Q.val ≤ T' := by
    refine ⟨L' m z,?_,(hL' m z).2.2⟩
    have W := (hL' m z).1.trans (Nat.le_ceil (1/((t/2)^2-Δ')))
    have H : (L' m z).card ≤ ⌈1/((t/2)^2-Δ')⌉₊ := by exact_mod_cast W
    exact H.trans (Nat.le_succ _)
  apply Hglobal n f hf hList'
  let S := (a : Fin n → Bool) × (Exterior a → Letter)
  let localList (a : S) := L (maskFinset a.1) (maskExteriorWord a.1 a.2)
  have hList (a : S) : (localList a).card ≤ N := by
    have W := (hL (maskFinset a.1) (maskExteriorWord a.1 a.2)).1.trans (Nat.le_ceil (1/(t^2-Δ)))
    have H : (localList a).card ≤ ⌈1/(t^2-Δ)⌉₊ := by exact_mod_cast W
    exact H.trans (Nat.le_succ _)
  let dummy : U := ⟨fun _ _ => 1,fun _ _ => norm_one⟩
  obtain ⟨list,hlist⟩ := exists_slot_paddedShortlist localList dummy N hList
  let slots (a : Fin n → Bool) (x : Exterior a → Letter) := list ⟨a,x⟩
  let Good (a : Fin n → Bool) (x : Exterior a → Letter) := (localList ⟨a,x⟩).Nonempty
  refine Hsource n t 0 f slots Good ?_ ?_
  · intro a x hgood j
    have hl : slots a x j ∈ localList ⟨a,x⟩ := (hlist ⟨a,x⟩ _).mpr ⟨hgood,j,rfl⟩
    exact (hL (maskFinset a) (maskExteriorWord a x)).2.1 _ hl
  · let G (a : Fin n → Bool) (z : OldExterior a) := ∃ P : U,
      τ ≤ phaseSliceScore (fun i => i ∈ maskFinset a) w f P.val (maskExteriorWord a z)
    have hgood : μ ≤ ∑ p : Fin n → Bool, bernoulliWordMass ρ p *
        ∑ z : OldExterior p, uniformWord z * (if G p z then 1 else 0) := by
      exact (Hlocal f g h hf hg hh hcor).trans_eq (local_unit_witness_mass_source ρ τ f)
    have hP := latent_phase_pair_mass ρ τ T hρ.le hρ1.le hτ.le 0 f hf G L
      (fun p z hz => by
        obtain ⟨P,hP⟩ := hz
        exact ⟨P,hP⟩)
      (fun m z P hP => (hL m z).2.2 P hP)
    apply ((mul_le_mul_of_nonneg_left hgood (sq_nonneg (τ/2))).trans hP).trans
    apply Finset.sum_le_sum
    intro a _
    let o := optionAsRestriction (fun i => outcome (a i))
    let x := fun i => (o.2 i).1
    let y := fun i => (o.2 i).2
    by_cases hp : latentPhasePairEvent 0 T L o
    · obtain ⟨P,hPm,Q,hQm,hPQ⟩ := hp
      have hmP : P ∈ localList ⟨o.1,x⟩ := hPm
      have hmQ : Q ∈ localList ⟨o.1,y⟩ := hQm
      obtain ⟨hx,j,hj⟩ := (hlist ⟨o.1,x⟩ P).mp hmP
      obtain ⟨hy,k,hk⟩ := (hlist ⟨o.1,y⟩ Q).mp hmQ
      have hE : Good o.1 x ∧ Good o.1 y ∧ ∃ j k,
          maskedPhaseDistance (maskFinset o.1) 0 (slots o.1 x j).val (slots o.1 y k).val ≤ 4*T := by
        refine ⟨hx,hy,j,k,?_⟩
        change maskedPhaseDistance (maskFinset o.1) 0 (list ⟨o.1,x⟩ j).val (list ⟨o.1,y⟩ k).val ≤ _
        rwa [hj,hk]
      have hp' : latentPhasePairEvent 0 T L o := ⟨P,hPm,Q,hQm,hPQ⟩
      rw [ite_eq_left hp',ite_eq_left hE,mul_one]
    · rw [ite_eq_right hp,mul_zero]
      split
      · apply Finset.prod_nonneg
        intro i _
        unfold sourceMass
        refine mul_nonneg (mul_nonneg ?_ (by norm_num)) ?_
        · cases (a i).1 <;> simp [bernoulliBitMass,hρ.le,hρ1.le]
        · split
          · norm_num [ternaryNoiseWeight]
          · split <;> norm_num [ternaryNoiseWeight]
      · exact le_rfl

#print axioms ternary_correlation_global_low_degree
end Green17
