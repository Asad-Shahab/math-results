module
public import Green17.FiniteClusterCover

/-! Finite good-vertex and good-edge selection for the direct-product vote.
Uses only nonnegativity, stationarity/reversibility, and averaged path losses. -/
public section
open scoped BigOperators
namespace Green17
namespace VoteGoodEdges
open Classical
variable {X : Type*} [Fintype X]

@[expose] noncomputable def edgeMass (μ : X → ℝ) (K : X → X → ℝ) (a : X × X) : ℝ :=
  μ a.1 * K a.1 a.2

@[expose] noncomputable def degree (K : X → X → ℝ) (E : X → X → Prop) (a : X) : ℝ :=
  ∑ b, if E a b then K a b else 0

theorem edgeMass_left_marginal (μ : X → ℝ) (K : X → X → ℝ)
    (hnorm : ∀ a, ∑ b, K a b = 1) (T : X → Prop) :
    finitePairEventMass (edgeMass μ K) (fun q => T q.1) = ∑ a, if T a then μ a else 0 := by
  unfold finitePairEventMass
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : T a <;> simp [h, edgeMass, ← Finset.mul_sum, hnorm]

theorem edgeMass_symm (μ : X → ℝ) (K : X → X → ℝ)
    (hrev : ∀ a b, μ a * K a b = μ b * K b a) (T : X × X → Prop) :
    finitePairEventMass (edgeMass μ K) T =
      finitePairEventMass (edgeMass μ K) (fun q => T q.swap) := by
  unfold finitePairEventMass
  refine Fintype.sum_equiv (Equiv.prodComm X X) _ _ ?_
  rintro ⟨a,b⟩
  change (if T (a,b) then μ a * K a b else 0) =
    (if T (a,b) then μ b * K b a else 0)
  rw [hrev a b]

theorem edgeMass_cons_left_degree (μ : X → ℝ) (K : X → X → ℝ)
    (E : X → X → Prop) (T : X → Prop) :
    finitePairEventMass (edgeMass μ K) (fun q => E q.1 q.2 ∧ T q.1) =
      ∑ a, if T a then μ a * degree K E a else 0 := by
  unfold finitePairEventMass
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : T a
  · simp only [h,and_true,ite_true,degree, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hab : E a b <;> simp [hab,edgeMass]
  · simp [h]

theorem edgeMass_drop (μ : X → ℝ) (K : X → X → ℝ) (Q B : X × X → Prop)
    (_hμ : ∀ a, 0 ≤ μ a) (_hK : ∀ a b, 0 ≤ K a b) :
    finitePairEventMass (edgeMass μ K) Q ≤
      finitePairEventMass (edgeMass μ K) (fun q => Q q ∧ B q) +
        finitePairEventMass (edgeMass μ K) (fun q => Q q ∧ ¬ B q) := by
  unfold finitePairEventMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro q _
  by_cases hq : Q q <;> by_cases hb : B q <;> simp [hq,hb]

theorem edgeMass_mono (μ : X → ℝ) (K : X → X → ℝ) (Q B : X × X → Prop)
    (hμ : ∀ a, 0 ≤ μ a) (hK : ∀ a b, 0 ≤ K a b)
    (h : ∀ q, Q q → B q) :
    finitePairEventMass (edgeMass μ K) Q ≤ finitePairEventMass (edgeMass μ K) B := by
  apply Finset.sum_le_sum
  intro q _
  by_cases hq : Q q
  · simp [hq,h q hq]
  · by_cases hb : B q <;> simp [hq,hb,edgeMass,mul_nonneg (hμ _) (hK _ _)]

theorem finite_markov_bound {Y : Type*} [Fintype Y] (w f : Y → ℝ)
    (t B : ℝ) (hw : ∀ y, 0 ≤ w y) (hf : ∀ y, 0 ≤ f y)
    (ht : 0 < t) (hB : ∑ y, w y * f y ≤ B) :
    (∑ y, if t < f y then w y else 0) ≤ B / t := by
  apply (le_div_iff₀ ht).2
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum ?_).trans hB
  intro y _
  by_cases h : t < f y
  · simpa [h] using mul_le_mul_of_nonneg_left h.le (hw y)
  · simpa [h] using mul_nonneg (hw y) (hf y)

theorem drop_low_degree_left (μ : X → ℝ) (K : X → X → ℝ) (E : X → X → Prop)
    (a : ℝ) (hμ : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1) (ha : 0 ≤ a) :
    finitePairEventMass (edgeMass μ K) (fun q => E q.1 q.2 ∧ degree K E q.1 < a) ≤ a := by
  rw [edgeMass_cons_left_degree μ K E (fun x => degree K E x < a)]
  calc
    _ ≤ ∑ x, μ x * a := by
      apply Finset.sum_le_sum
      intro x _
      by_cases hd : degree K E x < a
      · simp only [hd,ite_true]
        exact mul_le_mul_of_nonneg_left hd.le (hμ x)
      · simp [hd,mul_nonneg (hμ x) ha]
    _ = _ := by rw [← Finset.sum_mul,hμ1,one_mul]

theorem restrict_both_loss (μ : X → ℝ) (K : X → X → ℝ) (E : X → X → Prop)
    (G : X → Prop) (a : ℝ)
    (hrev : ∀ x y, μ x * K x y = μ y * K y x)
    (hsymm : ∀ x y, E x y ↔ E y x)
    (hμ : ∀ x, 0 ≤ μ x) (hK : ∀ x y, 0 ≤ K x y)
    (hbad : finitePairEventMass (edgeMass μ K) (fun q => E q.1 q.2 ∧ ¬ G q.1) ≤ a) :
    finitePairEventMass (edgeMass μ K) (fun q => E q.1 q.2) ≤
      finitePairEventMass (edgeMass μ K) (fun q => E q.1 q.2 ∧ G q.1 ∧ G q.2) + 2*a := by
  have hbad' : finitePairEventMass (edgeMass μ K) (fun q => E q.1 q.2 ∧ ¬ G q.2) ≤ a := by
    rw [edgeMass_symm μ K hrev]
    convert hbad using 2
    funext q
    exact propext (and_congr (hsymm q.2 q.1) Iff.rfl)
  have h1 := edgeMass_drop μ K (fun q => E q.1 q.2) (fun q => G q.1) hμ hK
  have h2 := edgeMass_drop μ K (fun q => E q.1 q.2 ∧ G q.1) (fun q => G q.2) hμ hK
  have h3 := edgeMass_mono μ K (fun q => (E q.1 q.2 ∧ G q.1) ∧ ¬ G q.2)
    (fun q => E q.1 q.2 ∧ ¬ G q.2) hμ hK (fun _ h => ⟨h.1.1,h.2⟩)
  simp only [and_assoc] at h2 h3
  linarith

/-- Retain a uniformly positive mass of consistent edges after excluding
small degree, high expected two-edge loss and high expected three-edge loss. -/
theorem select_good_edges (μ : X → ℝ) (K : X → X → ℝ) (E : X → X → Prop)
    (U : X → ℝ) (V : X × X → ℝ) (ε B₂ B₃ : ℝ)
    (hε : 0 < ε) (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃)
    (hμ : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1)
    (hK : ∀ x y, 0 ≤ K x y) (hnorm : ∀ x, ∑ y, K x y = 1)
    (hrev : ∀ x y, μ x * K x y = μ y * K y x)
    (hE : ∀ x y, E x y ↔ E y x)
    (hU : ∀ x, 0 ≤ U x) (hV : ∀ q, 0 ≤ V q)
    (hUav : ∑ x, μ x * U x ≤ B₂)
    (hVav : ∑ q, edgeMass μ K q * V q ≤ B₃)
    (hcons : ε ≤ finitePairEventMass (edgeMass μ K) (fun q => E q.1 q.2)) :
    let a := ε / 8
    let T₂ := (B₂ + 1) / a
    let T₃ := (B₃ + 1) / a
    let G := fun x => a ≤ degree K E x ∧ U x ≤ T₂
    (3 * ε) / 8 ≤ finitePairEventMass (edgeMass μ K)
      (fun q => E q.1 q.2 ∧ G q.1 ∧ G q.2 ∧ V q ≤ T₃) := by
  dsimp only
  let a := ε / 8
  let T₂ := (B₂ + 1) / a
  let T₃ := (B₃ + 1) / a
  let G := fun x => a ≤ degree K E x ∧ U x ≤ T₂
  have ha : 0 < a := by positivity
  have ht₂ : 0 < T₂ := div_pos (by linarith) ha
  have ht₃ : 0 < T₃ := div_pos (by linarith) ha
  have hcalc (B : ℝ) (hB : 0 ≤ B) : B / ((B+1)/a) ≤ a := by
    apply (div_le_iff₀ (div_pos (by linarith) ha)).2
    calc
      B ≤ B + 1 := by linarith
      _ = a * ((B+1)/a) := by field_simp
  have hu := (finite_markov_bound μ U T₂ B₂ hμ hU ht₂ hUav).trans (hcalc B₂ hB₂)
  have hv := (finite_markov_bound (edgeMass μ K) V T₃ B₃
    (fun q => mul_nonneg (hμ q.1) (hK q.1 q.2)) hV ht₃ hVav).trans (hcalc B₃ hB₃)
  have hdrop := drop_low_degree_left μ K E a hμ hμ1 ha.le
  have bad : finitePairEventMass (edgeMass μ K) (fun q => E q.1 q.2 ∧ ¬ G q.1) ≤ 2*a := by
    calc
      _ ≤ finitePairEventMass (edgeMass μ K) (fun q => E q.1 q.2 ∧ degree K E q.1 < a) +
          finitePairEventMass (edgeMass μ K) (fun q => T₂ < U q.1) := by
        unfold finitePairEventMass
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro q _
        have hnon : 0 ≤ edgeMass μ K q := mul_nonneg (hμ q.1) (hK q.1 q.2)
        by_cases he : E q.1 q.2 <;> by_cases hd : degree K E q.1 < a <;>
          by_cases hu' : T₂ < U q.1 <;>
          simp [G, he, hd, hu', not_le.mpr, le_of_not_gt, hnon]
      _ ≤ a + a := add_le_add hdrop (by
        rw [edgeMass_left_marginal μ K hnorm (fun x => T₂ < U x)]
        exact hu)
      _ = _ := by ring
  have H := restrict_both_loss μ K E G (2*a) hrev hE hμ hK bad
  have D := edgeMass_drop μ K (fun q => E q.1 q.2 ∧ G q.1 ∧ G q.2)
    (fun q => V q ≤ T₃) hμ hK
  have D' := edgeMass_mono μ K
    (fun q => (E q.1 q.2 ∧ G q.1 ∧ G q.2) ∧ ¬ V q ≤ T₃)
    (fun q => T₃ < V q) hμ hK (fun _ h => lt_of_not_ge h.2)
  have Hva : finitePairEventMass (edgeMass μ K) (fun q => T₃ < V q) ≤ a := hv
  simp only [and_assoc] at D D'
  change (3*ε)/8 ≤ finitePairEventMass (edgeMass μ K)
    (fun q => E q.1 q.2 ∧ G q.1 ∧ G q.2 ∧ V q ≤ T₃)
  dsimp only [a] at H Hva
  linarith

#print axioms select_good_edges

end VoteGoodEdges
end Green17
