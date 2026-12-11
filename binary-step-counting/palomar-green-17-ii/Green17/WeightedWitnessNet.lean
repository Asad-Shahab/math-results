module
public import Green17.FiniteClusterCover
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Nat.Find

/-! Weighted packing of finitely many witness slots gives a uniform short
net even if the ambient label space is infinite (BKLM VI Lemma 7.8). -/
public section
open scoped BigOperators
namespace Green17
namespace WeightedWitnessNet
open Classical
variable {T Z : Type*} [Fintype Z]

@[expose] noncomputable def witnessSet (witness : T → Z → Prop) (a : T) : Finset Z :=
  Finset.univ.filter (witness a)

theorem packed_card (μ : Z → ℝ) (S : T → Finset Z) (q B : ℝ)
    (c : Finset T) (hμ : ∀ z, 0 ≤ μ z) (hq : 0 < q) (hB : ∑ z, μ z ≤ B)
    (hm : ∀ a ∈ c, q ≤ finiteSubsetMass μ (S a))
    (hpair : ∀ a ∈ c, ∀ b ∈ c, a ≠ b → Disjoint (S a) (S b)) :
    (c.card : ℝ) ≤ B/q := by
  apply (le_div_iff₀ hq).2
  calc
    _ = ∑ _a ∈ c, q := by simp [nsmul_eq_mul]
    _ ≤ ∑ a ∈ c, finiteSubsetMass μ (S a) := Finset.sum_le_sum hm
    _ = ∑ z ∈ c.biUnion S, μ z := by
      symm
      exact Finset.sum_biUnion (fun a ha b hb h => hpair a ha b hb h)
    _ ≤ ∑ z, μ z := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun z _ _ => hμ z)
    _ ≤ B := hB

/-- A maximal family of pairwise disjoint witness sets is a finite cover
of all large witness sets by intersection. -/
theorem exists_maximal_witness_net (μ : Z → ℝ) (S : T → Finset Z) (q B : ℝ)
    (hμ : ∀ z, 0 ≤ μ z) (hq : 0 < q) (hB : ∑ z, μ z ≤ B) :
    ∃ c : Finset T, (c.card : ℝ) ≤ B/q ∧
      (∀ a ∈ c, q ≤ finiteSubsetMass μ (S a)) ∧
      ∀ a, q ≤ finiteSubsetMass μ (S a) →
        ∃ b ∈ c, ∃ z, z ∈ S a ∧ z ∈ S b := by
  let Good (c : Finset T) := (∀ a ∈ c, q ≤ finiteSubsetMass μ (S a)) ∧
    ∀ a ∈ c, ∀ b ∈ c, a ≠ b → Disjoint (S a) (S b)
  have cap (c : Finset T) (hc : Good c) := packed_card μ S q B c hμ hq hB hc.1 hc.2
  let feasible (n : ℕ) := ∃ c, Good c ∧ (c : Finset T).card = n
  have hz : feasible 0 := ⟨∅,by simp [Good],rfl⟩
  let m := Nat.findGreatest feasible ⌊B/q⌋₊
  obtain ⟨c,hc,hcm⟩ : feasible m := Nat.findGreatest_spec (Nat.zero_le _) hz
  refine ⟨c,cap c hc,hc.1,?_⟩
  intro a ha
  by_contra! hbad
  have himp (b : T) (hb : b ∈ c) : Disjoint (S a) (S b) := by
    rw [Finset.disjoint_left]
    intro z hz'
    exact hbad b hb z hz'
  have han : a ∉ c := by
    intro ha'
    have h := himp a ha'
    have he : S a = ∅ := by simpa using h
    rw [he] at ha
    have hh : finiteSubsetMass μ (∅ : Finset Z) = 0 := by simp [finiteSubsetMass]
    rw [hh] at ha
    exact hq.not_ge ha
  have hins : Good (insert a c) := by
    refine ⟨?_,?_⟩
    · intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact ha
      · exact hc.1 b hb
    · intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with hx' | hx'
      · subst x
        rcases Finset.mem_insert.mp hy with hy' | hy'
        · exact (hxy hy'.symm).elim
        · exact himp y hy'
      · rcases Finset.mem_insert.mp hy with hy' | hy'
        · subst y
          exact (himp x hx').symm
        · exact hc.2 x hx' y hy' hxy
  have hn : (insert a c).card = m+1 := by rw [Finset.card_insert_of_notMem han,hcm]
  have hlimit := Nat.le_floor (cap _ hins)
  rw [hn] at hlimit
  have hcontra : m+1 ≤ m := Nat.le_findGreatest (P := feasible) hlimit ⟨insert a c,hins,hn⟩
  omega

/-- In a squared metric a shared near witness gives a factor-four net. -/
theorem exists_weighted_shortlist (μ : Z → ℝ) (value : Z → T) (Valid : Z → Prop)
    (d : T → T → ℝ) (K q B : ℝ)
    (hμ : ∀ z, 0 ≤ μ z) (hq : 0 < q) (hB : ∑ z, μ z ≤ B)
    (htri : ∀ a b z, d a b ≤ 2*(d a z+d b z)) :
    let S := fun a => witnessSet (fun b z => Valid z ∧ d b (value z) ≤ K) a
    ∃ c : Finset T, (c.card : ℝ) ≤ B/q ∧
      (∀ a ∈ c, q ≤ finiteSubsetMass μ (S a)) ∧
      ∀ a, q ≤ finiteSubsetMass μ (S a) → ∃ b ∈ c, d a b ≤ 4*K := by
  dsimp only
  let S := witnessSet (fun b z => Valid z ∧ d b (value z) ≤ K)
  obtain ⟨c,hc,hvalid,hcover⟩ := exists_maximal_witness_net μ S q B hμ hq hB
  refine ⟨c,hc,hvalid,?_⟩
  intro a ha
  obtain ⟨b,hb,z,hza,hzb⟩ := hcover a ha
  simp only [S,witnessSet,Finset.mem_filter,Finset.mem_univ,true_and] at hza hzb
  exact ⟨b,hb,(htri a b (value z)).trans (by linarith [hza.2,hzb.2])⟩

#print axioms exists_weighted_shortlist
end WeightedWitnessNet
end Green17
