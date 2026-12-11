module
public import Green17.WeightedOrthogonality
public import Green17.ProductOverlapRestriction
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! A dimension-free shortlist for near-orthogonal witnesses, as in BKLM VI §7. -/
public section
open scoped BigOperators
namespace Green17

/-- A finite packing of strongly correlated unit tests with pairwise
overlap at most delta has size at most one over epsilon squared minus delta. -/
theorem weightedCorrelatedPacking_card {A J : Type*} [Fintype A] [Fintype J]
    (w : A → ℝ) (f : A → ℂ) (v : J → A → ℂ) (ε δ : ℝ)
    (hw : ∀ a, 0 ≤ w a) (hf : (∑ a, w a * ‖f a‖^2) ≤ 1)
    (hε : 0 < ε) (hδ : 0 ≤ δ) (hgap : δ < ε^2)
    (hunit : ∀ j, finiteWeightedInner w (v j) (v j) = 1)
    (hcor : ∀ j, ε ≤ ‖finiteWeightedInner w f (v j)‖)
    (hpair : ∀ i j, i ≠ j → ‖finiteWeightedInner w (v i) (v j)‖ ≤ δ) :
    (Fintype.card J : ℝ) ≤ 1/(ε^2 - δ) := by
  classical
  let N : ℝ := Fintype.card J
  by_cases hN : N = 0
  · change N ≤ _
    rw [hN]
    positivity
  have hNp : 0 < N := lt_of_le_of_ne (by positivity) (Ne.symm hN)
  let z (j : J) := finiteWeightedInner w f (v j)
  let c (j : J) := z j / (‖z j‖ : ℂ)
  let G (x : A) := ∑ j, c j * v j x
  have hzn (j : J) : 0 < ‖z j‖ := hε.trans_le (hcor j)
  have hco (j : J) : ‖c j‖ = 1 := by
    dsimp [c]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hzn j)]
    exact div_self (hzn j).ne'
  have halign (j : J) : star (c j) * z j = (‖z j‖ : ℂ) := by
    have hn : (‖z j‖ : ℂ) ≠ 0 := by exact_mod_cast (hzn j).ne'
    dsimp [c]
    rw [map_div₀, Complex.conj_ofReal]
    rw [div_mul_eq_mul_div]
    apply (div_eq_iff hn).2
    rw [← Complex.ofReal_mul, ← pow_two, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
  have hlin : finiteWeightedInner w f G = ∑ j, (‖z j‖ : ℂ) := by
    unfold finiteWeightedInner G
    simp only [star_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← halign]
    unfold z finiteWeightedInner
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [star_mul]
    ring
  have hlow : N*ε ≤ ‖finiteWeightedInner w f G‖ := by
    rw [hlin, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun j _ => norm_nonneg (z j))]
    simpa [N] using (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hcor j))
  have hnG : 0 ≤ ∑ a, w a * ‖G a‖^2 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hw a) (sq_nonneg _)
  have hupper : (∑ a, w a * ‖G a‖^2) ≤ N*(1+N*δ) := by
    have heq : (∑ a, w a * ‖G a‖^2) = ‖finiteWeightedInner w G G‖ := by
      rw [finiteWeightedInner_self, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnG]
    rw [heq]
    change ‖finiteWeightedInner w (fun a => ∑ j, c j * v j a) (fun a => ∑ j, c j * v j a)‖ ≤ _
    rw [finiteWeightedInner_sum_mul]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i, ∑ j, ‖c i * star (c j) * finiteWeightedInner w (v i) (v j)‖ :=
        Finset.sum_le_sum fun i _ => norm_sum_le _ _
      _ ≤ ∑ i : J, ∑ j : J, ((if i = j then (1:ℝ) else 0) + δ) := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        simp only [norm_mul, norm_star, hco, one_mul]
        by_cases hij : i = j
        · subst j
          rw [hunit]
          simp [hδ]
        · simpa [hij] using hpair i j hij
      _ = _ := by simp [Finset.sum_add_distrib,N]; ring
  have hcs := finiteWeightedInner_norm_sq_le_weightedSq w f G hw
  have hs : (N*ε)^2 ≤ N*(1+N*δ) := (pow_le_pow_left₀ (mul_nonneg hNp.le hε.le) hlow 2).trans
    (hcs.trans ((mul_le_of_le_one_left hnG hf).trans hupper))
  have hs' : N*(ε^2-δ) ≤ 1 := by
    by_contra bad
    have hh := mul_lt_mul_of_pos_left (lt_of_not_ge bad) hNp
    nlinarith only [hh, hs]
  exact (le_div_iff₀ (sub_pos.mpr hgap)).2 hs'

private theorem weightedOverlap_symm {A : Type*} [Fintype A] (w : A → ℝ) (f g : A → ℂ) :
    ‖finiteWeightedInner w f g‖ = ‖finiteWeightedInner w g f‖ := by
  have h : star (finiteWeightedInner w f g) = finiteWeightedInner w g f := by
    unfold finiteWeightedInner
    rw [star_sum]
    apply Finset.sum_congr rfl
    intro a _
    simp only [star_mul, star_star, show ∀ r : ℝ, star (r : ℂ) = r from Complex.conj_ofReal]
    ring
  rw [← h, norm_star]

/-- A finite shortlist that captures every strongly correlated unit test.
The ambient type of tests need not be finite. -/
theorem weightedCorrelatedShortList {A T : Type*} [Fintype A]
    (w : A → ℝ) (f : A → ℂ) (v : T → A → ℂ) (ε δ : ℝ)
    (hw : ∀ a, 0 ≤ w a) (hf : (∑ a, w a * ‖f a‖^2) ≤ 1)
    (hε : 0 < ε) (hδ : 0 ≤ δ) (hgap : δ < ε^2)
    (hunit : ∀ j, finiteWeightedInner w (v j) (v j) = 1) :
    ∃ s : Finset T, (s.card : ℝ) ≤ 1/(ε^2-δ) ∧
      (∀ j ∈ s, ε ≤ ‖finiteWeightedInner w f (v j)‖) ∧
      ∀ j, ε ≤ ‖finiteWeightedInner w f (v j)‖ →
        ∃ i ∈ s, δ ≤ ‖finiteWeightedInner w (v j) (v i)‖ := by
  classical
  let Good (s : Finset T) : Prop :=
    (∀ j ∈ s, ε ≤ ‖finiteWeightedInner w f (v j)‖) ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ‖finiteWeightedInner w (v i) (v j)‖ ≤ δ)
  let B := 1/(ε^2-δ)
  have hcap (s : Finset T) (hs : Good s) : (s.card : ℝ) ≤ B := by
    have h := weightedCorrelatedPacking_card w f (fun j : s => v j) ε δ hw hf hε hδ hgap
      (fun j => hunit j) (fun j => hs.1 j j.property)
      (fun i j hne => hs.2 i i.property j j.property (fun h => hne (Subtype.ext h)))
    rwa [Fintype.card_coe] at h
  let feasible (n : ℕ) : Prop := ∃ s : Finset T, Good s ∧ s.card = n
  have hzero : feasible 0 := ⟨∅, by simp [Good], rfl⟩
  let m := Nat.findGreatest feasible ⌊B⌋₊
  obtain ⟨s,hs,hsm⟩ : feasible m := Nat.findGreatest_spec (Nat.zero_le _) hzero
  refine ⟨s,hcap s hs,hs.1,?_⟩
  intro j hj
  by_cases hjs : j ∈ s
  · refine ⟨j,hjs,?_⟩
    rw [hunit,norm_one]
    apply hgap.le.trans
    have hx := finiteWeightedInner_norm_sq_le_weightedSq w f (v j) hw
    have hy : (∑ a, w a * ‖v j a‖^2) = 1 := by
      apply Complex.ofReal_injective
      rw [← finiteWeightedInner_self, hunit, Complex.ofReal_one]
    rw [hy,mul_one] at hx
    exact (pow_le_pow_left₀ hε.le hj 2).trans (hx.trans hf)
  · by_contra hbad
    have hsep (i : T) (hi : i ∈ s) : ‖finiteWeightedInner w (v j) (v i)‖ ≤ δ :=
      le_of_lt (lt_of_not_ge fun h => hbad ⟨i,hi,h⟩)
    have hinsert : Good (insert j s) := by
      constructor
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact hj
        · exact hs.1 i hi
      · intro i hi k hk hne
        rcases Finset.mem_insert.mp hi with hij | his
        · subst i
          rcases Finset.mem_insert.mp hk with hkj | hks
          · exact (hne hkj.symm).elim
          · exact hsep _ hks
        · rcases Finset.mem_insert.mp hk with hkj | hks
          · subst k
            rw [weightedOverlap_symm w (v i) (v j)]
            exact hsep _ his
          · exact hs.2 i his k hks hne
    have hn : (insert j s).card = m+1 := by rw [Finset.card_insert_of_notMem hjs,hsm]
    have hlimit := Nat.le_floor (hcap _ hinsert)
    rw [hn] at hlimit
    have hcontra : m+1 ≤ m := Nat.le_findGreatest (P := feasible) hlimit ⟨insert j s,hinsert,hn⟩
    omega

end Green17

#print axioms Green17.weightedCorrelatedPacking_card
#print axioms Green17.weightedCorrelatedShortList
