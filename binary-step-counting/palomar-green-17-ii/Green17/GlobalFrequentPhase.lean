module
public import Green17.GlobalPhaseChoice
public import Green17.FrequentPhaseNet

/-! Frequent local witnesses propagate to children, whose bounded nets
enable the direct-product test to choose one globally frequent phase. -/
public section
open scoped BigOperators
namespace Green17
open Classical FairChildMaskLaw

theorem frequentPhaseMass_of_near {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S] (m : Finset I) (σ : S) (w : I → S → ℝ)
    (f : (I → S) → ℂ) (P Q : I → S → ℂ) (ε K D : ℝ)
    (hw : ∀ i s, 0 ≤ w i s) (hD : maskedPhaseDistance m σ P Q ≤ D) :
    frequentPhaseMass m σ w f Q ε K ≤
      frequentPhaseMass m σ w f P ε (2*(D+K)) := by
  unfold frequentPhaseMass
  apply Finset.sum_le_sum
  intro a _
  let H (R : UnitPhaseWord I S) := ε ≤ phaseSliceScore (fun i => i ∈ m) w f R.val a
  by_cases ha : ∃ R : UnitPhaseWord I S, H R ∧ maskedPhaseDistance m σ Q R.val ≤ K
  · obtain ⟨R,hR,hd⟩ := ha
    have htri := maskedPhaseDistance_triangle m σ P R.val Q
    rw [maskedPhaseDistance_symm m σ R.val Q] at htri
    have h : maskedPhaseDistance m σ P R.val ≤ 2*(D+K) := by linarith
    rw [ite_eq_left (show ∃ R : UnitPhaseWord I S, H R ∧ maskedPhaseDistance m σ Q R.val ≤ K from ⟨R,hR,hd⟩),
      ite_eq_left (show ∃ R : UnitPhaseWord I S, H R ∧ maskedPhaseDistance m σ P R.val ≤ 2*(D+K) from ⟨R,hR,h⟩)]
  · rw [ite_eq_right ha]
    split
    · exact Finset.prod_nonneg fun i _ => hw i.val (a i)
    · exact le_rfl

/-- Once a positive mass of intermediate masks has a frequent witness, fixed
radius nets and fair-child comparison produce a single global frequent unit phase. -/
theorem global_frequent_phase_of_parents {S : Type} [Fintype S]
    (σ : S) (N : ℕ) (r ε τ q K R : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (hε : 0 < ε) (hτ : 0 < τ) (hq : 0 < q) (hK : 0 ≤ K) (hR : 0 ≤ R) :
    ∃ C δ : ℝ, 0 < δ ∧
    ∀ (n : ℕ) (w : Fin n → S → ℝ) (f : (Fin n → S) → ℂ),
    (∀ i s, 0 ≤ w i s) → (∀ i, ∑ s, w i s = 1) → (∀ x, ‖f x‖ ≤ 1) →
    (∀ (m : Finset (Fin n)) (z : {i : Fin n // i ∉ m} → S),
      ∃ L : Finset (UnitPhaseWord (Fin n) S), L.card ≤ N ∧
        ∀ P : UnitPhaseWord (Fin n) S, τ/2 ≤ phaseSliceScore (fun i => i ∈ m) w f P.val z →
          ∃ Q ∈ L, maskedPhaseDistance m σ P.val Q.val ≤ R) →
    (ε ≤ ∑ a : Fin n → Bool, if ∃ P : UnitPhaseWord (Fin n) S,
      q ≤ frequentPhaseMass (maskFinset a) σ w f P.val τ K then bernoulliWordMass r a else 0) →
    ∃ G : UnitPhaseWord (Fin n) S, (∀ i, G.val i σ = 1) ∧
      δ ≤ ∑ a : Fin n → Bool,
        if q*(τ/2) ≤ frequentPhaseMass (maskFinset a) σ w f G.val (τ/2) C
        then bernoulliWordMass (childBias r) a else 0 := by
  let s := q*(τ/2)
  have hs : 0 < s := by positivity
  let N' := ⌈(N:ℝ)/s⌉₊ + 1
  have hN' : 0 < N' := by omega
  obtain ⟨C,δ,hδ,H⟩ := global_phase_choice_of_parent_lists σ N' hN' r ε (8*(K+R))
    hr hr1 hε (by positivity)
  refine ⟨2*(C+K),δ,hδ,?_⟩
  intro n w f hw hw1 hf hLoc hPa
  choose L hL using hLoc
  let W := Fin n → Bool
  let U := UnitPhaseWord (Fin n) S
  let d (a : W) (P : U) := frequentPhaseMass (maskFinset a) σ w f P.val (τ/2) K
  have hn (a : W) := exists_frequent_phase_net (maskFinset a) σ w f (τ/2) K R s N
    (L (maskFinset a)) hw hw1 hs (fun z => (hL _ z).1) (fun z => (hL _ z).2)
  choose A hA using hn
  have hCard (a : W) : (A a).card ≤ N' := by
    have he := (hA a).1.trans (Nat.le_ceil ((N:ℝ)/s))
    have he' : (A a).card ≤ ⌈(N:ℝ)/s⌉₊ := by exact_mod_cast he
    exact he'.trans (Nat.le_succ _)
  let dummy : U := ⟨fun _ _ => 1,fun _ _ => norm_one⟩
  obtain ⟨l,hl⟩ := exists_slot_paddedShortlist A dummy N' hCard
  let Pa (a : W) := ∃ P : U, q ≤ frequentPhaseMass (maskFinset a) σ w f P.val τ K
  let Ch (a : W) := (A a).Nonempty
  have hW (p : W) (hp : Pa p) : ∃ P : U,
      ∀ a, childOf p a → Ch a ∧ ∃ j, maskedPhaseDistance (maskFinset a) σ P.val (l a j).val ≤ 8*(K+R) := by
    obtain ⟨P,hP⟩ := hp
    refine ⟨P,?_⟩
    intro a ha
    have h := frequentPhaseMass_child (maskFinset p) (maskFinset a)
      (maskFinset_subset_of_child ha) σ w f P.val τ K hτ.le hw hw1 hf
    have hg : s ≤ d a P := (mul_le_mul_of_nonneg_right hP (by positivity)).trans h
    obtain ⟨Q,hQ,hDQ⟩ := (hA a).2.2 P hg
    obtain ⟨hCh,j,hj⟩ := (hl a Q).mp hQ
    exact ⟨hCh,j,by simpa [hj] using hDQ⟩
  obtain ⟨G,hG,hmass⟩ := H n Pa Ch l hPa hW
  refine ⟨G,hG,hmass.trans ?_⟩
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : Ch a ∧ ∃ j, maskedPhaseDistance (maskFinset a) σ G.val (l a j).val ≤ C
  · obtain ⟨ha',j,hD⟩ := ha
    have hmem : l a j ∈ A a := (hl a _).mpr ⟨ha',j,rfl⟩
    have hh : s ≤ d a (l a j) := (hA a).2.1 _ hmem
    have hfq := frequentPhaseMass_of_near (maskFinset a) σ w f G.val (l a j).val (τ/2) K C hw hD
    have Hq : q*(τ/2) ≤ frequentPhaseMass (maskFinset a) σ w f G.val (τ/2) (2*(C+K)) :=
      hh.trans hfq
    rw [ite_eq_left (show Ch a ∧ ∃ j, maskedPhaseDistance (maskFinset a) σ G.val (l a j).val ≤ C
      from ⟨ha',j,hD⟩),ite_eq_left Hq]
  · rw [ite_eq_right ha]
    split
    · have hp := childParameters r hr hr1
      exact bernoulliWordMass_nonneg _ hp.1.le hp.2.1.le a
    · exact le_rfl

#print axioms global_frequent_phase_of_parents
end Green17
