module
public import Green17.CharacteristicLimitNested

/-! Nested characteristic labels at a countable family of tolerances on one ultrafilter. -/
public section
open scoped BigOperators Topology
namespace Green17.CharacteristicRefinement
open Green17 Filter

structure CharacteristicLevel {ι : Type} (n : ι → ℕ) where
  Cells : Type
  finiteCells : Fintype Cells
  label : ∀ i, TWord (n i) → Cells

noncomputable instance CharacteristicLevel.instFintypeCells {ι : Type} {n : ι → ℕ}
    (A : CharacteristicLevel n) : Fintype A.Cells := A.finiteCells

structure CharacteristicAdvance {ι : Type} (U : Ultrafilter ι) (n : ι → ℕ)
    (mark : ∀ i, TWord (n i) → Bool) (ε : ℝ) (old : CharacteristicLevel n) where
  N : ℕ
  D : ℕ
  r : ℕ
  δ : ℝ
  δpos : 0 < δ
  δle : δ ≤ 1
  rle : r ≤ N
  part : LimitCharacteristicPartitionOver U n old.Cells D (δ/8) r
  good : ∀ᶠ i in (U : Filter ι), ∀ g h : TWord (n i) → ℂ,
    (∀ x, ‖g x‖ ≤ 1) → (∀ x, ‖h x‖ ≤ 1) →
      ‖tensorCorr ternaryBaseMass g
        (residual (tensorWordMass ternaryNoiseWeight) (fun x => if mark i x then 1 else 0)
          (part.label (by positivity) old.label i)) h‖ < ε

@[expose] noncomputable def CharacteristicAdvance.level {ι : Type} {U : Ultrafilter ι} {n : ι → ℕ}
    {mark : ∀ i, TWord (n i) → Bool} {ε : ℝ} {old : CharacteristicLevel n}
    (A : CharacteristicAdvance U n mark ε old) : CharacteristicLevel n where
  Cells := A.part.Label
  finiteCells := inferInstance
  label := A.part.label (by have := A.δpos; positivity) old.label

noncomputable def CharacteristicAdvance.choose {ι : Type} (U : Ultrafilter ι) (n : ι → ℕ)
    (mark : ∀ i, TWord (n i) → Bool) (ε : ℝ) (hε : 0 < ε) (old : CharacteristicLevel n) :
    CharacteristicAdvance U n mark ε old := by
  apply Classical.choice
  obtain ⟨N,D,δ,hδ,hδ1,step⟩ := exists_limit_characteristic_partition_over ε hε
  obtain ⟨r,hr,A,hA⟩ := step U n mark old.label
  exact ⟨⟨N,D,r,δ,hδ,hδ1,hr,A,hA⟩⟩

/-- Recursive finite levels share one set of index dimensions, one target sequence,
and one ultrafilter; level zero is an arbitrary original finite factor. -/
@[expose] noncomputable def characteristicCascade {ι : Type} (U : Ultrafilter ι) (n : ι → ℕ)
    (mark : ∀ i, TWord (n i) → Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
    (base : CharacteristicLevel n) : ℕ → CharacteristicLevel n
  | 0 => base
  | k+1 => (CharacteristicAdvance.choose U n mark (ε k) (hε k)
      (characteristicCascade U n mark ε hε base k)).level

@[expose] noncomputable def characteristicCascadeStep {ι : Type} (U : Ultrafilter ι) (n : ι → ℕ)
    (mark : ∀ i, TWord (n i) → Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
    (base : CharacteristicLevel n) (k : ℕ) :
    CharacteristicAdvance U n mark (ε k) (characteristicCascade U n mark ε hε base k) :=
  CharacteristicAdvance.choose U n mark (ε k) (hε k) (characteristicCascade U n mark ε hε base k)

@[expose] noncomputable def characteristicCascadeProject {ι : Type} (U : Ultrafilter ι) (n : ι → ℕ)
    (mark : ∀ i, TWord (n i) → Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
    (base : CharacteristicLevel n) (k : ℕ) :
    (characteristicCascade U n mark ε hε base (k+1)).Cells →
      (characteristicCascade U n mark ε hε base k).Cells :=
  (characteristicCascadeStep U n mark ε hε base k).part.forget

theorem characteristicCascadeProject_label {ι : Type} (U : Ultrafilter ι) (n : ι → ℕ)
    (mark : ∀ i, TWord (n i) → Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
    (base : CharacteristicLevel n) (k : ℕ) (i : ι) (x : TWord (n i)) :
    characteristicCascadeProject U n mark ε hε base k
      ((characteristicCascade U n mark ε hε base (k+1)).label i x) =
        (characteristicCascade U n mark ε hε base k).label i x := by
  let A := characteristicCascadeStep U n mark ε hε base k
  exact A.part.forget_label (by have := A.δpos; positivity) _ i x

theorem characteristicCascade_good {ι : Type} (U : Ultrafilter ι) (n : ι → ℕ)
    (mark : ∀ i, TWord (n i) → Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
    (base : CharacteristicLevel n) (k : ℕ) :
    ∀ᶠ i in (U : Filter ι), ∀ g h : TWord (n i) → ℂ,
      (∀ x, ‖g x‖ ≤ 1) → (∀ x, ‖h x‖ ≤ 1) →
        ‖tensorCorr ternaryBaseMass g
          (residual (tensorWordMass ternaryNoiseWeight) (fun x => if mark i x then 1 else 0)
            ((characteristicCascade U n mark ε hε base (k+1)).label i)) h‖ < ε k :=
  (characteristicCascadeStep U n mark ε hε base k).good

/-- The full characteristic construction uses a countable family of phase
sequences, finitely many selected at each stage. -/
@[expose] noncomputable def characteristicCascadePhase {ι : Type} (U : Ultrafilter ι) (n : ι → ℕ)
    (mark : ∀ i, TWord (n i) → Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
    (base : CharacteristicLevel n)
    (j : (k : ℕ) × Fin (characteristicCascadeStep U n mark ε hε base k).r) :
    ∀ i, UnitPhaseWord (Fin (n i)) (Fin 3) :=
  (characteristicCascadeStep U n mark ε hε base j.1).part.phases j.2

#print axioms characteristicCascade_good
#print axioms characteristicCascadeProject_label
#print axioms characteristicCascadePhase
end Green17.CharacteristicRefinement
