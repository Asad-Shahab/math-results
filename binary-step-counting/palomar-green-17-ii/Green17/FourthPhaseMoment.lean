module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-! Exact finite fourth moments for independent fourth roots of unity. -/
public section
open scoped BigOperators
namespace Green17

@[expose] def fourthPhase (q : Fin 4) : ℂ :=
  if q = 0 then 1 else if q = 1 then -1 else if q = 2 then Complex.I else -Complex.I

theorem fourthPhase_scalar (a b : ℕ) (ha : a ≤ 2) (hb : b ≤ 2) :
    (∑ q : Fin 4, fourthPhase q ^ a * star (fourthPhase q) ^ b) =
      if a = b then 4 else 0 := by
  interval_cases a <;> interval_cases b <;>
    simp [Fin.sum_univ_four, fourthPhase, pow_succ, Complex.conj_I,
      Complex.I_mul_I] <;> ring

def phaseMultiplicity {ι : Type*} [DecidableEq ι] (i j x : ι) : ℕ :=
  (if x = i then 1 else 0) + (if x = j then 1 else 0)

theorem phaseMultiplicity_le {ι : Type*} [DecidableEq ι] (i j x : ι) :
    phaseMultiplicity i j x ≤ 2 := by
  unfold phaseMultiplicity
  split <;> split <;> decide

theorem phaseMultiplicity_count {ι : Type*} [DecidableEq ι] (i j x : ι) :
    phaseMultiplicity i j x = Multiset.count x (i ::ₘ j ::ₘ (0 : Multiset ι)) := by
  simp [phaseMultiplicity, Multiset.count_cons, Multiset.count_singleton, add_comm]

theorem product_phaseMultiplicity {ι : Type*} [DecidableEq ι] [Fintype ι]
    {R : Type*} [CommMonoid R] (g : ι → R) (i j : ι) :
    (∏ x, g x ^ phaseMultiplicity i j x) = g i * g j := by
  have h (x a : ι) : g x ^ (if x = a then 1 else 0 : ℕ) = if x = a then g x else 1 := by
    split <;> simp
  simp only [phaseMultiplicity, pow_add, h, Finset.prod_mul_distrib, Finset.prod_ite_eq',
    Finset.mem_univ, ite_true]

/-- Uniform average on all independent choices of fourth roots of unity. -/
@[expose] noncomputable def fourthPhaseExpect {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Fin 4) → ℂ) : ℂ :=
  (∑ ω, f ω) / (4 : ℂ) ^ Fintype.card ι

theorem fourthPhase_moment {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i j k l : ι) :
    fourthPhaseExpect (fun ω => fourthPhase (ω i) * fourthPhase (ω j) *
      star (fourthPhase (ω k) * fourthPhase (ω l))) =
      if (i ::ₘ j ::ₘ (0 : Multiset ι)) = k ::ₘ l ::ₘ 0 then 1 else 0 := by
  let g (x : ι) (q : Fin 4) :=
    fourthPhase q ^ phaseMultiplicity i j x * star (fourthPhase q) ^ phaseMultiplicity k l x
  have h (ω : ι → Fin 4) :
      (∏ x, g x (ω x)) = fourthPhase (ω i) * fourthPhase (ω j) *
        star (fourthPhase (ω k) * fourthPhase (ω l)) := by
    unfold g
    rw [Finset.prod_mul_distrib, product_phaseMultiplicity, product_phaseMultiplicity]
    simp
  have factored :
      (∑ ω : ι → Fin 4, ∏ x, g x (ω x)) = ∏ x, ∑ q : Fin 4, g x q := by
    simpa only [Fintype.piFinset_univ] using Finset.sum_prod_piFinset Finset.univ g
  have scalar (x : ι) :
      (∑ q, g x q) = if phaseMultiplicity i j x = phaseMultiplicity k l x then 4 else 0 :=
    fourthPhase_scalar _ _ (phaseMultiplicity_le _ _ _) (phaseMultiplicity_le _ _ _)
  have den : (4 : ℂ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (by norm_num)
  unfold fourthPhaseExpect
  simp only [← h, factored, scalar]
  by_cases he : (i ::ₘ j ::ₘ (0 : Multiset ι)) = k ::ₘ l ::ₘ 0
  · have hh (x : ι) : phaseMultiplicity i j x = phaseMultiplicity k l x := by
      simp only [phaseMultiplicity_count, he]
    simp only [ite_eq_left he, hh, ite_true, Finset.prod_const, Finset.card_univ, div_self den]
  · have hbad : ∃ x, phaseMultiplicity i j x ≠ phaseMultiplicity k l x := by
      simpa only [Multiset.ext, ← phaseMultiplicity_count, not_forall] using he
    obtain ⟨x, hx⟩ := hbad
    have hz : (∏ y : ι, (if phaseMultiplicity i j y = phaseMultiplicity k l y then (4 : ℂ) else 0)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ x) (ite_eq_right hx)
    rw [ite_eq_right he, hz, zero_div]

#print axioms fourthPhase_moment
theorem phasePair_eq_iff {ι : Type*} [DecidableEq ι] (i j k l : ι) :
    (i ::ₘ j ::ₘ (0 : Multiset ι)) = k ::ₘ l ::ₘ 0 ↔
      (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  by_cases h : i = k
  · subst k
    simp only [Multiset.cons_inj_right, Multiset.cons_inj_left, true_and]
    exact ⟨Or.inl, fun h => h.elim id (fun q => q.2.trans q.1)⟩
  · constructor
    · intro he
      have ik : i ∈ k ::ₘ l ::ₘ (0 : Multiset ι) := by rw [← he]; simp
      have il : i = l := by simpa [h] using ik
      subst l
      have eq : i ::ₘ j ::ₘ (0 : Multiset ι) = i ::ₘ k ::ₘ 0 := by
        rw [← Multiset.cons_swap k i]
        exact he
      exact Or.inr ⟨rfl, by simpa using eq⟩
    · rintro (⟨hn, _⟩ | ⟨rfl,rfl⟩)
      · exact (h hn).elim
      · exact Multiset.cons_swap _ _ _

theorem phasePair_contract {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : ι → ι → ι → ι → ℂ) (i j : ι) :
    (∑ k, ∑ l, if (i ::ₘ j ::ₘ (0 : Multiset ι)) = k ::ₘ l ::ₘ 0 then K i j k l else 0) =
      K i j i j + if i = j then 0 else K i j j i := by
  simp only [phasePair_eq_iff]
  by_cases hij : i = j
  · subst j
    have disj (k l : ι) : (i = k ∧ i = l) ∨ (i = l ∧ i = k) ↔ (i = k ∧ i = l) := by tauto
    simp_rw [disj, ite_and, ← Finset.ite_sum_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, add_zero]
  · have point (k l : ι) :
        (if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then K i j k l else 0) =
        (if i = k ∧ j = l then K i j k l else 0) +
        (if j = k ∧ i = l then K i j k l else 0) := by
      by_cases a : i = k ∧ j = l <;> by_cases b : j = k ∧ i = l
      · exact (hij (a.1.trans b.1.symm)).elim
      · rw [ite_eq_left a, ite_eq_right b, add_zero]
        exact ite_eq_left (Or.inl a)
      · rw [ite_eq_right a, ite_eq_left b, zero_add]
        exact ite_eq_left (Or.inr ⟨b.2,b.1⟩)
      · have nb : ¬(i=l ∧ j=k) := fun q => b ⟨q.2,q.1⟩
        simp [a,b,nb]
    simp_rw [point, Finset.sum_add_distrib, ite_and, ← Finset.ite_sum_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, ite_eq_right hij]

theorem fourthPhaseExpect_sum {ι T : Type*} [Fintype ι] [DecidableEq ι] [Fintype T]
    (f : T → (ι → Fin 4) → ℂ) :
    fourthPhaseExpect (fun ω => ∑ t, f t ω) = ∑ t, fourthPhaseExpect (f t) := by
  unfold fourthPhaseExpect
  rw [Finset.sum_comm]
  simp only [div_eq_mul_inv, Finset.sum_mul]

theorem fourthPhaseExpect_mul_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℂ) (f : (ι → Fin 4) → ℂ) :
    fourthPhaseExpect (fun ω => c * f ω) = c * fourthPhaseExpect f := by
  simp only [fourthPhaseExpect, ← Finset.mul_sum, mul_div_assoc]

/-- Apply the exact moment to any scalar-weighted, already-expanded quartic form.
The second term excludes repeated indices, so its diagonal is not counted twice. -/
theorem fourthPhase_weightedPairs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : ι → ι → ι → ι → ℂ) :
    fourthPhaseExpect (fun ω => ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
      K i j k l * (fourthPhase (ω i) * fourthPhase (ω j) *
        star (fourthPhase (ω k) * fourthPhase (ω l)))) =
       ∑ i : ι, ∑ j : ι, (K i j i j + (if i = j then 0 else K i j j i)) := by
  simp_rw [fourthPhaseExpect_sum, fourthPhaseExpect_mul_left, fourthPhase_moment,
    mul_ite, mul_one, mul_zero, phasePair_contract]

/-- Under symmetry in the conjugate pair, the result is the diagonal plus
twice the sum over **ordered** distinct pairs. -/
theorem fourthPhase_weightedPairs_symmetric {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : ι → ι → ι → ι → ℂ) (symm : ∀ i j, K i j j i = K i j i j) :
    fourthPhaseExpect (fun ω => ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
      K i j k l * (fourthPhase (ω i) * fourthPhase (ω j) *
        star (fourthPhase (ω k) * fourthPhase (ω l)))) =
      (∑ i, K i i i i) + 2 * (∑ i, ∑ j, if i = j then 0 else K i j i j) := by
  rw [fourthPhase_weightedPairs]
  have h (i : ι) : (∑ j, K i j i j) = K i i i i + (∑ j, if i = j then 0 else K i j i j) := by
    have hp (j : ι) : K i j i j =
        (if i = j then K i j i j else 0) + (if i = j then 0 else K i j i j) := by
      split <;> simp
    calc
      _ = ∑ j, ((if i = j then K i j i j else 0) + (if i = j then 0 else K i j i j)) :=
        Finset.sum_congr rfl fun j _ => hp j
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i)]
  simp_rw [symm, Finset.sum_add_distrib, h]
  rw [Finset.sum_add_distrib]
  ring

#print axioms fourthPhase_weightedPairs
#print axioms fourthPhase_weightedPairs_symmetric
end Green17
