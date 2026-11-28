module
public import Green17.CharacteristicWitnessModelLabels

public section
open Filter Set MeasureTheory
open scoped Topology
namespace Green17.CharacteristicRefinement
open Green17

variable {ι : Type} (U : Ultrafilter ι) (n : ι → ℕ)
variable (mark : ∀ i, TWord (n i) → Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
variable (base : CharacteristicLevel n)
local notation "A" => characteristicCascade U n mark ε hε base
local notation "J" => CascadeWitnessIndex U n mark ε hε base
local notation "T" => characteristicCascadeStep U n mark ε hε base
local notation "W" => cascadeWitnessData U n mark ε hε base

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]

/-- Every actual cascade level has measurable cells with null frontier, once
the continuous full witness law has the chosen scalar boundary certificates. -/
theorem cascadeEvaluate_cell_regular
    (μ : Measure Ω) (b : Ω → base.Cells) (v : J → Ω → ℂ)
    (hb : ∀ a, MeasurableSet {z | b z = a} ∧ μ (frontier {z | b z = a}) = 0)
    (hv : ∀ j, Continuous (v j))
    (hn : ∀ j, μ ((fun z => ‖v j z‖) ⁻¹' {(W j).clip}) = 0)
    (hr : ∀ j (e : ℤ), μ ((Complex.re ∘ v j) ⁻¹' {(W j).shiftRe+(e : ℝ)*((T j.1).δ/8)}) = 0)
    (hi : ∀ j (e : ℤ), μ ((Complex.im ∘ v j) ⁻¹' {(W j).shiftIm+(e : ℝ)*((T j.1).δ/8)}) = 0)
    (k : ℕ) (a : (A k).Cells) :
    MeasurableSet {z | cascadeEvaluate U n mark ε hε base (b z) (fun j => v j z) k = a} ∧
      μ (frontier {z | cascadeEvaluate U n mark ε hε base (b z) (fun j => v j z) k = a}) = 0 := by
  induction k with
  | zero => exact hb a
  | succ k ih =>
    let B z := cascadeEvaluate U n mark ε hε base (b z) (fun j => v j z) k
    exact (T k).part.evaluate_cell_regular (by have := (T k).δpos; positivity)
      μ B (fun j => v ⟨k,j⟩) ih (fun j => hv ⟨k,j⟩)
      (fun j => hn ⟨k,j⟩) (fun j e => hr ⟨k,j⟩ e) (fun j e => hi ⟨k,j⟩ e) a

/-- Convert the grid certificates for the selected witnesses into regular
cells for any exact joint weak observation law with these coordinates. -/
theorem cascadeEvaluate_cell_regular_of_joint
    (μ : ProbabilityMeasure Ω) (b : Ω → base.Cells) (v : J → Ω → ℂ)
    (hb : ∀ a, MeasurableSet {z | b z = a} ∧ (μ : Measure Ω) (frontier {z | b z = a}) = 0)
    (hv : ∀ j, Continuous (v j))
    (E : ∀ i, TWord (n i) → Ω)
    (hμ : Tendsto (fun i => empiricalProbability (tensorWordMass ternaryNoiseWeight)
      (ternaryWordMass_mem (n i)).1 (ternaryWordMass_mem (n i)).2 (E i))
        (U : Filter ι) (𝓝 μ))
    (he : ∀ j, ∀ᶠ i in (U : Filter ι), v j ∘ E i = (W j).value i)
    (k : ℕ) (a : (A k).Cells) :
    MeasurableSet {z | cascadeEvaluate U n mark ε hε base (b z) (fun j => v j z) k = a} ∧
      (μ : Measure Ω) (frontier {z | cascadeEvaluate U n mark ε hε base (b z) (fun j => v j z) k = a}) = 0 := by
  have H (j : J) := (W j).grid.boundary_of_joint E μ hμ (v j) (hv j) (he j)
  exact cascadeEvaluate_cell_regular U n mark ε hε base μ b v hb hv
    (fun j => (H j).1) (fun j e => (H j).2.1 e) (fun j e => (H j).2.2 e) k a

#print axioms cascadeEvaluate_cell_regular_of_joint
end Green17.CharacteristicRefinement
