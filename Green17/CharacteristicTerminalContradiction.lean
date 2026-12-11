module
public import Green17.MarkedCharacteristicTransfer

public section
open MeasureTheory Filter Set
open scoped Topology
namespace Green17.CharacteristicModel
open Green17.CharacteristicRefinement

/-- Once the marked and unmarked laws have been identified, positive
limiting density rules out a zero empirical ternary triple count. -/
theorem characteristicCascade_ne_zero_of_marked_terminal {I : Type}
    (U : Ultrafilter I) (n : I → ℕ) (mark : ∀ i, TWord (n i) → Bool)
    (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (hzero : Tendsto ε atTop (𝓝 0))
    (base : CharacteristicLevel n) (c : ℂ)
    (hc : Tendsto (fun i => selfTernaryCorr (fun x : TWord (n i) => if mark i x then 1 else 0))
      (U : Filter I) (𝓝 c))
    {X : Type*} [MeasurableSpace X]
    {Y : ℕ → Type*} [∀ k, Fintype (Y k)] [∀ k, MeasurableSpace (Y k)]
    [∀ k, MeasurableSingletonClass (Y k)]
    (μ : Measure (X × Bool)) [IsProbabilityMeasure μ]
    (ν : Measure (Fin 3 → X × Bool)) [IsProbabilityMeasure ν]
    (hRole : ∀ j, ν.map (fun z => z j) = μ)
    (a : ∀ k, X → Y k) (ha : ∀ k, Measurable (a k))
    (π : ∀ k, Y (k+1) → Y k) (hπ : ∀ k, Measurable (π k))
    (hcoh : ∀ k x, π k (a (k+1) x) = a k x)
    (hHit : ∀ Q : Set X, MeasurableSet Q → 0 < (μ.map Prod.fst) Q →
      0 < ν {z | ∀ j, (z j).1 ∈ Q})
    (hpos : 0 < μ.real (Prod.snd ⁻¹' ({true} : Set Bool)))
    (hTables : ∀ k, Tendsto (fun i => selfTernaryCorr
        (levelApproximation mark (characteristicCascade U n mark ε hε base (k+1)) i))
        (U : Filter I) (𝓝 (Complex.ofReal (∫ z,
          modelCellMean μ (a k ∘ Prod.fst) (Prod.snd ⁻¹' ({true} : Set Bool)) (a k (z 0).1) *
          modelCellMean μ (a k ∘ Prod.fst) (Prod.snd ⁻¹' ({true} : Set Bool)) (a k (z 1).1) *
          modelCellMean μ (a k ∘ Prod.fst) (Prod.snd ⁻¹' ({true} : Set Bool)) (a k (z 2).1) ∂ν)))) :
    0 < c.re := by
  obtain ⟨L,hL,hlim⟩ := marked_characteristic_count_pos μ ν hRole a ha π hπ hcoh hHit hpos
  have hm := characteristicCascade_counting_limit U n mark ε hε base c _ hzero hc hTables
  have hlim' := Complex.continuous_ofReal.continuousAt.tendsto.comp hlim
  have he : c = Complex.ofReal L := tendsto_nhds_unique hm hlim'
  rw [he,Complex.ofReal_re]
  exact hL

#print axioms characteristicCascade_ne_zero_of_marked_terminal
end Green17.CharacteristicModel
