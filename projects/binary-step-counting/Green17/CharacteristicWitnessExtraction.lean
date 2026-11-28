module
public import Green17.CharacteristicLimitCascade
public import Green17.WitnessGridBoundaryTransfer

public section
open Filter MeasureTheory
open scoped Topology
namespace Green17.CharacteristicRefinement
open Green17 CharacteristicQuantization

structure CharacteristicWitnessData {ι : Type} (U : Ultrafilter ι) (n : ι → ℕ)
    (D : ℕ) (q : ℝ) where
  phase : ∀ i, UnitPhaseWord (Fin (n i)) (Fin 3)
  poly : ∀ i, TWord (n i) → ℂ
  clip : ℝ
  shiftRe : ℝ
  shiftIm : ℝ
  good : ∀ᶠ i in (U : Filter ι), (∀ j, (phase i).val j 0 = 1) ∧
    (∀ k, D < ternaryWordDegree k → complexTernaryCoeff (poly i) k = 0) ∧
    CharacteristicQuantization.energy (tensorWordMass ternaryNoiseWeight)
      (fun x => poly i x * wordProductTest (phase i).val x) ≤ 1
  grid : WitnessGridLimit (l := (U : Filter ι))
    (fun i => tensorWordMass (n := n i) ternaryNoiseWeight)
    (fun i => (ternaryWordMass_mem (n i)).1) (fun i => (ternaryWordMass_mem (n i)).2)
    (fun i x => poly i x * wordProductTest (phase i).val x) clip shiftRe shiftIm q

@[expose] noncomputable def CharacteristicWitnessData.value
    {ι : Type} {U : Ultrafilter ι} {n : ι → ℕ} {D : ℕ} {q : ℝ}
    (W : CharacteristicWitnessData U n D q) (i : ι) (x : TWord (n i)) : ℂ :=
  W.poly i x * wordProductTest (W.phase i).val x

@[expose] noncomputable def LimitCharacteristicPartitionOver.witness
    {ι : Type} {U : Ultrafilter ι} {n : ι → ℕ} {Y : Type} {D r : ℕ} {q : ℝ}
    (A : LimitCharacteristicPartitionOver U n Y D q r) :
    Fin r → CharacteristicWitnessData U n D q :=
  match A with
  | .start => Fin.elim0
  | .extend old P L M o₁ o₂ h hg => Fin.snoc old.witness ⟨P,L,M,o₁,o₂,h,hg⟩

theorem LimitCharacteristicPartitionOver.witness_phase
    {ι : Type} {U : Ultrafilter ι} {n : ι → ℕ} {Y : Type} {D r : ℕ} {q : ℝ}
    (A : LimitCharacteristicPartitionOver U n Y D q r) (j : Fin r) :
    (A.witness j).phase = A.phases j := by
  induction A with
  | start => exact Fin.elim0 j
  | @extend r old P L M o₁ o₂ h hg ih =>
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [LimitCharacteristicPartitionOver.witness,LimitCharacteristicPartitionOver.phases]
    · simpa [LimitCharacteristicPartitionOver.witness,LimitCharacteristicPartitionOver.phases] using ih j

/-- Rebuild the finite characteristic label from any evaluation of the same
selected witness slots. For the empirical evaluations this recovers the
original labels exactly, before taking any limits. -/
@[expose] noncomputable def LimitCharacteristicPartitionOver.evaluate
    {ι : Type} {U : Ultrafilter ι} {n : ι → ℕ} {Y : Type} {D r : ℕ} {q : ℝ}
    (A : LimitCharacteristicPartitionOver U n Y D q r) (hq : 0 < q)
    (base : Y) (v : Fin r → ℂ) : A.Label :=
  match A with
  | .start => base
  | .extend old _ _ M o₁ o₂ _ _ =>
    (old.evaluate hq base (v ∘ Fin.castSucc),shiftedFiniteLabel M o₁ o₂ q hq (v (Fin.last _)))

theorem LimitCharacteristicPartitionOver.evaluate_empirical
    {ι : Type} {U : Ultrafilter ι} {n : ι → ℕ} {Y : Type} {D r : ℕ} {q : ℝ}
    (A : LimitCharacteristicPartitionOver U n Y D q r) (hq : 0 < q)
    (base : ∀ i, TWord (n i) → Y) (i : ι) (x : TWord (n i)) :
    A.evaluate hq (base i x) (fun j => (A.witness j).value i x) = A.label hq base i x := by
  induction A with
  | start => rfl
  | @extend r old P L M o₁ o₂ h hg ih =>
    simp only [LimitCharacteristicPartitionOver.evaluate,LimitCharacteristicPartitionOver.witness,
      LimitCharacteristicPartitionOver.label,Function.comp_def,Fin.snoc_castSucc,Fin.snoc_last,
      CharacteristicWitnessData.value]
    exact congrArg (fun y : old.Label => (y,shiftedFiniteLabel M o₁ o₂ q hq
      (L i x * wordProductTest (P i).val x))) ih

theorem LimitCharacteristicPartitionOver.forget_evaluate
    {ι : Type} {U : Ultrafilter ι} {n : ι → ℕ} {Y : Type} {D r : ℕ} {q : ℝ}
    (A : LimitCharacteristicPartitionOver U n Y D q r) (hq : 0 < q)
    (b : Y) (v : Fin r → ℂ) : A.forget (A.evaluate hq b v) = b := by
  induction A with
  | start => rfl
  | extend _ _ _ _ _ _ _ _ ih => exact ih _

#print axioms LimitCharacteristicPartitionOver.evaluate_empirical
end Green17.CharacteristicRefinement
