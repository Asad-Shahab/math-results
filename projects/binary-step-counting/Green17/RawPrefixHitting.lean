module
public import Green17.TernaryPhaseSupportLaw
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod

public section
open MeasureTheory Set
open scoped ENNReal
namespace Green17.PrefixHitting

/-- Adding a discrete prefix with every diagonal atom in the support preserves
same-set hitting, including for nonrectangular sets. -/
theorem sameSetHit_prod_discreteDiagonal
    {A B Ω Ξ : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [Countable B] [MeasurableSingletonClass B] [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure A) (β : Measure B) [SFinite β] (ν : Measure Ω) (ξ : Measure Ξ) [SFinite ξ]
    (X : Fin 3 → Ω → A) (Y : Fin 3 → Ξ → B)
    (hX : ∀ W : Set A, MeasurableSet W → 0 < μ W →
      0 < ν {x | ∀ j, X j x ∈ W})
    (hY : ∀ b, 0 < ξ {y | ∀ j, Y j y = b})
    (D : Set (A × B)) (hD : MeasurableSet D) (hp : 0 < (μ.prod β) D) :
    0 < (ν.prod ξ) {q | ∀ j, (X j q.1,Y j q.2) ∈ D} := by
  classical
  let W (b : B) := {a | (a,b) ∈ D}
  have hW (b) : MeasurableSet (W b) :=
    hD.preimage (measurable_id.prodMk measurable_const)
  have hUnion : (⋃ b, W b ×ˢ ({b} : Set B)) = D := by
    ext p
    simp only [mem_iUnion,mem_prod,mem_singleton_iff,W,mem_setOf_eq]
    exact ⟨by rintro ⟨b,h,hb⟩; simpa only [← hb] using h, fun h => ⟨p.2,h,rfl⟩⟩
  have hpos := exists_measure_pos_of_not_measure_iUnion_null (μ := μ.prod β)
    (show (μ.prod β) (⋃ b, W b ×ˢ ({b} : Set B)) ≠ 0 by rw [hUnion]; exact hp.ne')
  obtain ⟨b,hb⟩ := hpos
  rw [Measure.prod_prod] at hb
  have hb' : 0 < μ (W b) := by
    by_contra! h
    rw [nonpos_iff_eq_zero.mp h, zero_mul] at hb
    exact (lt_irrefl _ hb)
  let H := {x | ∀ j, X j x ∈ W b}
  let E := {y | ∀ j, Y j y = b}
  have he : 0 < (ν.prod ξ) (H ×ˢ E) := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos (hX _ (hW b) hb').ne' (hY b).ne'
  apply he.trans_le (measure_mono ?_)
  intro q hq j
  have heq := hq.2 j
  have hmem := hq.1 j
  change (X j q.1,b) ∈ D at hmem
  simpa only [heq] using hmem

open PhaseHaar

theorem ternaryRawPrefix_diagonal_mass (n : ℕ) (w : Fin n → Fin 3) :
    (Measure.pi (fun _ : Fin n => (ternaryPhaseProbability : Measure ternaryPhaseSupport)))
      {x | ∀ j : Fin 3, (fun i => (x i).val j) = w} = (1/6 : ℝ≥0∞)^n := by
  let z (i : Fin n) : ternaryPhaseSupport :=
    ⟨fun _ => w i, Or.inl ⟨rfl,rfl⟩⟩
  have he : {x : Fin n → ternaryPhaseSupport | ∀ j : Fin 3, (fun i => (x i).val j) = w} = {z} := by
    ext x
    constructor
    · intro hx
      apply mem_singleton_iff.mpr
      funext i
      apply Subtype.ext
      funext j
      exact congrFun (hx j) i
    · intro hx
      rcases mem_singleton_iff.mp hx with rfl
      intro j
      rfl
  rw [he,Measure.pi_singleton]
  have ha (i : Fin n) : (ternaryPhaseProbability : Measure ternaryPhaseSupport) {z i} = (1/6 : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← Measure.real, ternaryPhaseProbability_atom]
    norm_num [ENNReal.ofReal_div_of_pos]
  simp only [ha,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

#print axioms sameSetHit_prod_discreteDiagonal
#print axioms ternaryRawPrefix_diagonal_mass
end Green17.PrefixHitting
