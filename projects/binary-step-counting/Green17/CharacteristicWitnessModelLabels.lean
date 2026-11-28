module
public import Green17.CharacteristicWitnessExtraction

public section
open Filter Set MeasureTheory
open scoped Topology
namespace Green17.CharacteristicRefinement
open Green17 CharacteristicQuantization AtomFreeGrid

theorem LimitCharacteristicPartitionOver.evaluate_cell_regular
    {ι : Type} {U : Ultrafilter ι} {n : ι → ℕ} {Y : Type} {D r : ℕ} {q : ℝ}
    (A : LimitCharacteristicPartitionOver U n Y D q r) (hq : 0 < q)
    {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (μ : Measure Ω) (b : Ω → Y) (v : Fin r → Ω → ℂ)
    (hb : ∀ a, MeasurableSet {z | b z = a} ∧ μ (frontier {z | b z = a}) = 0)
    (hv : ∀ j, Continuous (v j))
    (hn : ∀ j, μ ((fun z => ‖v j z‖) ⁻¹' {(A.witness j).clip}) = 0)
    (hr : ∀ j (e : ℤ), μ ((Complex.re ∘ v j) ⁻¹' {(A.witness j).shiftRe+(e : ℝ)*q}) = 0)
    (hi : ∀ j (e : ℤ), μ ((Complex.im ∘ v j) ⁻¹' {(A.witness j).shiftIm+(e : ℝ)*q}) = 0)
    (a : A.Label) :
    MeasurableSet {z | A.evaluate hq (b z) (fun j => v j z) = a} ∧
      μ (frontier {z | A.evaluate hq (b z) (fun j => v j z) = a}) = 0 := by
  induction A with
  | start => exact hb a
  | @extend r old P L M o₁ o₂ h hg ih =>
    let B : LimitCharacteristicPartitionOver U n Y D q (r+1) := .extend old P L M o₁ o₂ h hg
    let b₁ : old.Label := a.1
    let b₂ : Option ↥(shiftedBins M o₁ o₂ q) := a.2
    let E₁ : Set Ω := {z | old.evaluate hq (b z) (fun j => v j.castSucc z) = b₁}
    let E₂ : Set Ω := v (Fin.last r) ⁻¹' clippedComplexCell M o₁ o₂ q (b₂.map Subtype.val)
    change MeasurableSet {z | B.evaluate hq (b z) (fun j => v j z) = a} ∧
      μ (frontier {z | B.evaluate hq (b z) (fun j => v j z) = a}) = 0
    have hE : {z | B.evaluate hq (b z) (fun j => v j z) = a} = E₁ ∩ E₂ := by
      ext z
      simp only [B, E₁, E₂, LimitCharacteristicPartitionOver.evaluate, Function.comp_def,
        mem_ofPred_eq,mem_inter_iff,mem_preimage,← shiftedFiniteLabel_fiber hq]
      exact Prod.ext_iff
    have hOld := ih (fun j => v j.castSucc) (fun j => hv j.castSucc)
      (fun j => by simpa [LimitCharacteristicPartitionOver.witness] using hn j.castSucc)
      (fun j e => by simpa [LimitCharacteristicPartitionOver.witness] using hr j.castSucc e)
      (fun j e => by simpa [LimitCharacteristicPartitionOver.witness] using hi j.castSucc e) b₁
    have hNew : μ (frontier E₂) = 0 :=
      clippedComplexCell_null_frontier (hv (Fin.last r)) μ M o₁ o₂ q hq
        (by simpa [LimitCharacteristicPartitionOver.witness] using hn (Fin.last r))
        (fun e => by simpa [LimitCharacteristicPartitionOver.witness] using hr (Fin.last r) e)
        (fun e => by simpa [LimitCharacteristicPartitionOver.witness] using hi (Fin.last r) e) _
    rw [hE]
    exact ⟨hOld.1.inter ((clippedComplexCell_measurable _ _ _ _ _).preimage (hv _).measurable),
      null_frontier_inter μ hOld.2 hNew⟩

section Cascade
variable {ι : Type} (U : Ultrafilter ι) (n : ι → ℕ)
variable (mark : ∀ i, TWord (n i) → Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
variable (base : CharacteristicLevel n)
local notation "A" => characteristicCascade U n mark ε hε base
local notation "T" => characteristicCascadeStep U n mark ε hε base

abbrev CascadeWitnessIndex := (k : ℕ) × Fin (T k).r

@[expose] noncomputable def cascadeWitnessData (j : CascadeWitnessIndex U n mark ε hε base) :
    CharacteristicWitnessData U n (T j.1).D ((T j.1).δ/8) :=
  (T j.1).part.witness j.2

@[expose] noncomputable def cascadeEvaluate (b : base.Cells)
    (v : CascadeWitnessIndex U n mark ε hε base → ℂ) : (k : ℕ) → (A k).Cells
  | 0 => b
  | k+1 => (T k).part.evaluate (by have := (T k).δpos; positivity)
      (cascadeEvaluate b v k) (fun j => v ⟨k,j⟩)

theorem cascadeEvaluate_empirical (i : ι) (x : TWord (n i)) (k : ℕ) :
    cascadeEvaluate U n mark ε hε base (base.label i x)
      (fun j => (cascadeWitnessData U n mark ε hε base j).value i x) k = (A k).label i x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (T k).part.evaluate _ (cascadeEvaluate U n mark ε hε base (base.label i x)
      (fun j => (cascadeWitnessData U n mark ε hε base j).value i x) k) _ =
      (T k).part.label _ (A k).label i x
    rw [ih]
    exact (T k).part.evaluate_empirical _ (A k).label i x

theorem cascadeEvaluate_coherent (b : base.Cells)
    (v : CascadeWitnessIndex U n mark ε hε base → ℂ) (k : ℕ) :
    characteristicCascadeProject U n mark ε hε base k
      (cascadeEvaluate U n mark ε hε base b v (k+1)) =
      cascadeEvaluate U n mark ε hε base b v k :=
  (T k).part.forget_evaluate _ _ _

end Cascade

#print axioms LimitCharacteristicPartitionOver.evaluate_cell_regular
#print axioms cascadeEvaluate_empirical
end Green17.CharacteristicRefinement
