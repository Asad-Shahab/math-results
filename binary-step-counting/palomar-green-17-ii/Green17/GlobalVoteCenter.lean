module
public import Green17.BiasedNearPairGood
public import Green17.NearPairCenter
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Noisy consistency of votes and their pointwise fidelity give a genuine
global array close to the labels on a positive mass of masks. -/
public section
open scoped BigOperators
open MeasureTheory
namespace Green17
open Classical

private theorem voteTriangle_sq {L : Type*} [NormedAddCommGroup L] (a b c : L) :
    ‖a-c‖^2 ≤ 2*(‖a-b‖^2 + ‖b-c‖^2) := by
  have h : ‖a-c‖ ≤ ‖a-b‖+‖b-c‖ := by
    rw [show a-c=(a-b)+(b-c) by abel]
    exact norm_add_le _ _
  have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖a-b‖-‖b-c‖)]

/-- Choose an actual good vertex as the center. In particular, if every vote
selects its labels from a specified set, the global output does as well. -/
theorem qualitative_global_vote_center
    (p ell D ε : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hell : 0 ≤ ell) (hell1 : ell < 1) (hD : 0 ≤ D) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
        [FiniteDimensional ℝ L]
        (n : ℕ) (F V : (Fin n → Bool) → Fin n → L) (G : (Fin n → Bool) → Prop) (H : ℝ),
        (∀ b, G b → (∑ i ∈ Finset.univ.filter (fun i => b i = true),
          ‖V b i - F b i‖^2) ≤ H) →
        ε ≤ finitePairEventMass (biasedWordPairMass p ell)
          (fun q => G q.1 ∧ G q.2 ∧ (∑ i, ‖V q.1 i - V q.2 i‖^2) ≤ D) →
        ∃ a, G a ∧ δ ≤ ∑ b : Fin n → Bool,
          if G b ∧ (∑ i ∈ Finset.univ.filter (fun i => b i = true),
            ‖V a i - F b i‖^2) ≤ 2*(R^2+H)
          then bernoulliWordMass p b else 0 := by
  obtain ⟨R,hR,δ,hδ,transfer⟩ :=
    qualitative_biased_near_pair_transfer_on p ell (√D) ε hp hp1 hell hell1 hε
  refine ⟨R,hR,δ,hδ,?_⟩
  intro L _ _ _ n F V G H hV hnear
  let W := PiLp 2 (fun _ : Fin n => L)
  let : MeasurableSpace W := borel W
  let : BorelSpace W := ⟨rfl⟩
  let v (b : Fin n → Bool) : W := WithLp.toLp 2 (V b)
  have he (a b : Fin n → Bool) : ‖v a - v b‖^2 = ∑ i, ‖V a i - V b i‖^2 := by
    exact PiLp.norm_sq_eq_of_L2 (fun _ : Fin n => L) (v a-v b)
  have hnoisy : ε ≤ finitePairEventMass (biasedWordPairMass p ell)
      (fun q => G q.1 ∧ G q.2 ∧ ‖v q.1-v q.2‖ ≤ √D) := by
    apply hnear.trans
    apply Finset.sum_le_sum
    intro q _
    by_cases hx : G q.1 ∧ G q.2 ∧ (∑ i, ‖V q.1 i-V q.2 i‖^2) ≤ D
    · have hr : ‖v q.1-v q.2‖ ≤ √D := (Real.le_sqrt (norm_nonneg _) hD).2
        ((he q.1 q.2).trans_le hx.2.2)
      simp [hx,hr]
    · simp only [ite_eq_right hx]
      split
      · exact biasedWordPairMass_nonneg p ell hp.le hp1.le hell hell1.le q
      · rfl
  have hind := transfer n v G hnoisy
  obtain ⟨a,ha,haClose⟩ := exists_center_of_independent_close (bernoulliWordMass p) G
    (fun a b => ‖v a-v b‖ ≤ R) δ (bernoulliWordMass_nonneg p hp.le hp1.le)
    (bernoulliWordMass_total p).le hδ hind
  refine ⟨a,ha,haClose.trans ?_⟩
  apply Finset.sum_le_sum
  intro b _
  by_cases hb : G b ∧ ‖v a-v b‖ ≤ R
  · have hv := hV b hb.1
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hb.2 2
    rw [he] at hsq
    have hsub : (∑ i ∈ Finset.univ.filter (fun i => b i = true), ‖V a i-V b i‖^2) ≤ R^2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i _ _ => sq_nonneg ‖V a i-V b i‖)).trans hsq
    have hl : (∑ i ∈ Finset.univ.filter (fun i => b i = true), ‖V a i-F b i‖^2) ≤ 2*(R^2+H) := by
      calc
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i => b i = true),
              2*(‖V a i-V b i‖^2 + ‖V b i-F b i‖^2) :=
          Finset.sum_le_sum fun i _ => voteTriangle_sq _ _ _
        _ ≤ _ := by
          rw [← Finset.mul_sum,Finset.sum_add_distrib]
          exact mul_le_mul_of_nonneg_left (add_le_add hsub hv) (by norm_num)
    simp only [ite_eq_left hb,ite_eq_left (And.intro hb.1 hl),le_refl]
  · rw [ite_eq_right hb]
    split
    · exact bernoulliWordMass_nonneg p hp.le hp1.le b
    · rfl

end Green17
