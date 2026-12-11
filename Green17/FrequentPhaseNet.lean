module
public import Green17.ChildPhasePair

/-! A short mask-level net of frequent phase witnesses, admitting the same
actual (not padded or averaged) correlation witness probability. -/
public section
open scoped BigOperators
namespace Green17
open Classical WeightedWitnessNet SlotWitnessNet
variable {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]

theorem exists_frequent_phase_net (m : Finset I) (σ : S)
    (w : I → S → ℝ) (f : (I → S) → ℂ) (ε K R q : ℝ) (N : ℕ)
    (L : ({i : I // i ∉ m} → S) → Finset (UnitPhaseWord I S))
    (hw : ∀ i s, 0 ≤ w i s) (hw1 : ∀ i, ∑ s, w i s = 1)
    (hq : 0 < q) (hN : ∀ z, (L z).card ≤ N)
    (hL : ∀ z (P : UnitPhaseWord I S), ε ≤ phaseSliceScore (fun i => i ∈ m) w f P.val z →
      ∃ Q ∈ L z, maskedPhaseDistance m σ P.val Q.val ≤ R) :
    ∃ C : Finset (UnitPhaseWord I S), (C.card : ℝ) ≤ (N:ℝ)/q ∧
      (∀ P ∈ C, q ≤ frequentPhaseMass m σ w f P.val ε K) ∧
      ∀ P : UnitPhaseWord I S, q ≤ frequentPhaseMass m σ w f P.val ε K →
        ∃ Q ∈ C, maskedPhaseDistance m σ P.val Q.val ≤ 8*(K+R) := by
  let Z := {i : I // i ∉ m} → S
  let μ (z : Z) : ℝ := ∏ i, w i.val (z i)
  have hμ (z : Z) : 0 ≤ μ z := Finset.prod_nonneg fun i _ => hw i.val (z i)
  have hμ1 : ∑ z : Z, μ z = 1 := wordProductMass_total (fun i : {i : I // i ∉ m} => w i.val) (fun i => hw1 i.val)
  let dummy : UnitPhaseWord I S := ⟨fun _ _ => 1,fun _ _ => norm_one⟩
  obtain ⟨l,hl⟩ := exists_slot_paddedShortlist L dummy N hN
  let U := UnitPhaseWord I S
  let d (P Q : U) := maskedPhaseDistance m σ P.val Q.val
  let r := 2*(K+R)
  let T := {P : U // q ≤ frequentPhaseMass m σ w f P.val ε K}
  let Tw (z : Z × Fin N) := μ z.1
  let Ss (P : T) := witnessSet (fun Q (z : Z × Fin N) => (L z.1).Nonempty ∧ d Q (l z.1 z.2) ≤ r) P.val
  have cap : ∑ z, Tw z ≤ (N:ℝ) := by
    rw [Fintype.sum_prod_type]
    simp [Tw,nsmul_eq_mul,← Finset.mul_sum,hμ1]
  have Hcap (P : T) :
      frequentPhaseMass m σ w f P.val.val ε K ≤ finiteSubsetMass Tw (Ss P) := by
    unfold frequentPhaseMass finiteSubsetMass
    simp only [Ss,witnessSet,Finset.sum_filter,Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro z _
    by_cases hz : ∃ Q : U, ε ≤ phaseSliceScore (fun i => i ∈ m) w f Q.val z ∧ d P.val Q ≤ K
    · obtain ⟨Q,hQc,hQd⟩ := hz
      obtain ⟨A,hA,hR⟩ := hL z Q hQc
      obtain ⟨hLz,j,hj⟩ := (hl z A).mp hA
      have hD := maskedPhaseDistance_triangle m σ P.val.val A.val Q.val
      rw [maskedPhaseDistance_symm m σ A.val Q.val] at hD
      have hr : d P.val (l z j) ≤ r := by rw [hj]; change _ ≤ 2*(K+R); linarith
      have H := Finset.single_le_sum (f := fun i : Fin N =>
        if (L z).Nonempty ∧ d P.val (l z i) ≤ r then μ z else 0)
        (fun i _ => by split <;> simp [hμ]) (Finset.mem_univ j)
      have hgood : ∃ Q : U, ε ≤ phaseSliceScore (fun i => i ∈ m) w f Q.val z ∧
          maskedPhaseDistance m σ P.val.val Q.val ≤ K := ⟨Q,hQc,hQd⟩
      rw [ite_eq_left hgood]
      simpa [Tw,hLz,hr,μ] using H
    · have hn : ¬ ∃ Q : U, ε ≤ phaseSliceScore (fun i => i ∈ m) w f Q.val z ∧
          maskedPhaseDistance m σ P.val.val Q.val ≤ K := hz
      rw [ite_eq_right hn]
      exact Finset.sum_nonneg fun i _ => by split <;> simp [Tw,hμ]
  obtain ⟨c,hc,_,hcover⟩ := exists_maximal_witness_net Tw Ss q (N:ℝ)
    (fun z => hμ z.1) hq cap
  let e : T ↪ U := ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨c.map e,by simpa using hc,?_,?_⟩
  · intro P hp
    obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hp
    exact b.property
  · intro P hp
    let P' : T := ⟨P,hp⟩
    obtain ⟨b,hb,z,hza,hzb⟩ := hcover P' (hp.trans (Hcap P'))
    simp only [Ss,witnessSet,Finset.mem_filter,Finset.mem_univ,true_and] at hza hzb
    refine ⟨b.val, Finset.mem_map.mpr ⟨b,hb,rfl⟩,?_⟩
    have H := maskedPhaseDistance_triangle m σ P.val b.val.val (l z.1 z.2).val
    have H' := H.trans (show 2*(d P (l z.1 z.2)+d b.val (l z.1 z.2)) ≤ 2*(r+r) by
      linarith [hza.2,hzb.2])
    dsimp [r] at H'
    linarith

#print axioms exists_frequent_phase_net
end Green17
