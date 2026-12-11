module
public import Green17.WeightedWitnessNet
public import Green17.FiniteListChoice

/-! A finite number of candidates per exterior assignment, with uniform
weighted net bound and unchanged positive witness probability. -/
public section
open scoped BigOperators
namespace Green17
namespace SlotWitnessNet
open Classical WeightedWitnessNet
variable {T Z : Type*} [Fintype Z]

@[expose] noncomputable def slotWitnessMass {N : ℕ} (μ : Z → ℝ) (value : Z → Fin N → T)
    (valid : Z → Fin N → Prop) (d : T → T → ℝ) (K : ℝ) (a : T) : ℝ :=
  ∑ z, if ∃ i, valid z i ∧ d a (value z i) ≤ K then μ z else 0

private theorem mass_le_tags {N : ℕ} (μ : Z → ℝ) (value : Z → Fin N → T)
    (valid : Z → Fin N → Prop) (d : T → T → ℝ) (K : ℝ) (a : T) (hμ : ∀ z, 0 ≤ μ z) :
    slotWitnessMass μ value valid d K a ≤
      finiteSubsetMass (fun z : Z × Fin N => μ z.1)
        (witnessSet (fun a (z : Z × Fin N) => valid z.1 z.2 ∧ d a (value z.1 z.2) ≤ K) a) := by
  simp only [slotWitnessMass,finiteSubsetMass,witnessSet,Finset.sum_filter,Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro z _
  by_cases hz : ∃ i, valid z i ∧ d a (value z i) ≤ K
  · obtain ⟨i,hi⟩ := hz
    calc
      _ = μ z := ite_eq_left (show ∃ i, valid z i ∧ d a (value z i) ≤ K from ⟨i,hi⟩)
      _ = (if valid z i ∧ d a (value z i) ≤ K then μ z else 0) := (ite_eq_left hi).symm
      _ ≤ _ := Finset.single_le_sum (f := fun j : Fin N =>
        if valid z j ∧ d a (value z j) ≤ K then μ z else 0)
        (fun j _ => by split <;> simp [hμ]) (Finset.mem_univ i)
  · have hsum : 0 ≤ ∑ i : Fin N, if valid z i ∧ d a (value z i) ≤ K then μ z else 0 :=
      Finset.sum_nonneg fun i _ => by split <;> simp [hμ]
    simpa [hz] using hsum

/-- A uniform net for label arrays that are witnessed in a positive mass
of assignments. The output centers have the same positive witness mass. -/
theorem exists_slot_witness_net {N : ℕ} (μ : Z → ℝ) (value : Z → Fin N → T)
    (valid : Z → Fin N → Prop) (d : T → T → ℝ) (K q : ℝ)
    (hμ : ∀ z, 0 ≤ μ z) (hμ1 : ∑ z, μ z = 1) (hq : 0 < q)
    (ht : ∀ a b z, d a b ≤ 2*(d a z+d b z)) :
    ∃ c : Finset T, (c.card : ℝ) ≤ (N:ℝ)/q ∧
      (∀ a ∈ c, q ≤ slotWitnessMass μ value valid d K a) ∧
      ∀ a, q ≤ slotWitnessMass μ value valid d K a → ∃ b ∈ c, d a b ≤ 4*K := by
  let G := {a : T // q ≤ slotWitnessMass μ value valid d K a}
  let w (z : Z × Fin N) := μ z.1
  let S (a : G) := witnessSet (fun a (z : Z × Fin N) =>
    valid z.1 z.2 ∧ d a (value z.1 z.2) ≤ K) a.val
  have hW : (∑ z, w z) ≤ (N:ℝ) := by
    rw [Fintype.sum_prod_type]
    simp [w,nsmul_eq_mul,← Finset.mul_sum,hμ1]
  obtain ⟨c,hcard,_,hcover⟩ := exists_maximal_witness_net w S q (N:ℝ)
    (fun z => hμ z.1) hq hW
  let e : G ↪ T := ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨c.map e,by simpa using hcard,?_,?_⟩
  · intro a ha
    obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp ha
    exact b.property
  · intro a ha
    let a' : G := ⟨a,ha⟩
    have hmass : q ≤ finiteSubsetMass w (S a') := ha.trans (mass_le_tags μ value valid d K a hμ)
    obtain ⟨b,hb,z,hza,hzb⟩ := hcover a' hmass
    simp only [S,witnessSet,Finset.mem_filter,Finset.mem_univ,true_and] at hza hzb
    exact ⟨b.val,Finset.mem_map.mpr ⟨b,hb,rfl⟩,(ht _ _ _).trans (by linarith [hza.2,hzb.2])⟩

#print axioms exists_slot_witness_net
end SlotWitnessNet
end Green17
