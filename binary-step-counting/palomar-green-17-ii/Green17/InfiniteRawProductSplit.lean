module
public import Green17.ObservedPrefixFiltration

public section
open MeasureTheory ProbabilityTheory Filter
namespace Green17.PrefixHitting

variable {B : Type*} [MeasurableSpace B] (μ : Measure B) [IsProbabilityMeasure μ]

abbrev RawLater (B : Type*) (n : ℕ) := {i : ℕ // n ≤ i} → B

@[expose] noncomputable def rawLaterLaw (n : ℕ) : Measure (RawLater B n) :=
  (Measure.infinitePi fun _ : ℕ => μ).map (rawTail n)

instance (n : ℕ) : IsProbabilityMeasure (rawLaterLaw μ n) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_rawTail n).aemeasurable).mpr inferInstance

theorem rawSplit_preserving (n : ℕ) :
    MeasurePreserving (fun x => (rawPrefix n x,rawTail n x))
      (Measure.infinitePi fun _ : ℕ => μ)
      ((Measure.pi fun _ : Fin n => μ).prod (rawLaterLaw μ n)) := by
  refine ⟨(measurable_rawPrefix n).prodMk (measurable_rawTail n),?_⟩
  rw [(infiniteRawPrefix_independent μ n).map_prod_eq_prod_map_map
    (measurable_rawPrefix n).aemeasurable (measurable_rawTail n).aemeasurable,
    infiniteRawPrefix_map μ n]
  rfl

theorem rawJoin_preserving (n : ℕ) :
    MeasurePreserving (rawJoin (B := B) n)
      ((Measure.pi fun _ : Fin n => μ).prod (rawLaterLaw μ n))
      (Measure.infinitePi fun _ : ℕ => μ) := by
  refine ⟨measurable_rawJoin n,?_⟩
  rw [← (rawSplit_preserving μ n).map_eq, Measure.map_map (measurable_rawJoin n)
    (rawSplit_preserving μ n).measurable]
  rw [show rawJoin n ∘ (fun x : ℕ → B => (rawPrefix n x,rawTail n x)) = id from funext (rawJoin_recovers n)]
  exact Measure.map_id

variable {R : Type*} [MeasurableSpace R] (γ : Measure R) [IsProbabilityMeasure γ]

@[expose] def rawResidSplit (n : ℕ) (x : R × (ℕ → B)) :
    (R × (Fin n → B)) × RawLater B n := ((x.1,rawPrefix n x.2),rawTail n x.2)

theorem rawResidSplit_preserving (n : ℕ) :
    MeasurePreserving (rawResidSplit (R := R) (B := B) n)
      (γ.prod (Measure.infinitePi fun _ : ℕ => μ))
      ((γ.prod (Measure.pi fun _ : Fin n => μ)).prod (rawLaterLaw μ n)) :=
  ((measurePreserving_prodAssoc γ (Measure.pi fun _ : Fin n => μ) (rawLaterLaw μ n)).symm
    (MeasurableEquiv.prodAssoc : ((R × (Fin n → B)) × RawLater B n) ≃ᵐ (R × ((Fin n → B) × RawLater B n)))).comp
      ((MeasurePreserving.id γ).prod (rawSplit_preserving μ n))

@[expose] def rawResidHeadFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace (R × (ℕ → B))) :=
  observedPrefixFiltration (fun n => Prod.map id (rawPrefix (B := B) n))
    (fun n => measurable_id.prodMap (measurable_rawPrefix n))
    (fun n l h => Prod.map id (rawPrefixTransition n l h))
    (fun n l h => measurable_id.prodMap (measurable_rawPrefixTransition n l h))
    (fun n l h => rfl)

theorem rawResidHeadFiltration_exhausts :
    (⨆ n, rawResidHeadFiltration (R := R) (B := B) n) =
      (inferInstance : MeasurableSpace (R × (ℕ → B))) :=
  observations_prod_exhaust (fun _ => id) rawPrefix observations_id_exhaust rawPrefix_exhaust

#print axioms rawResidSplit_preserving
#print axioms rawResidHeadFiltration_exhausts
end Green17.PrefixHitting
