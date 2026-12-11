module
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! Positive mass at a support point survives independent products and
continuous maps, even when the resulting Gaussian law is singular. -/
public section
open MeasureTheory Set
open scoped ENNReal Topology
namespace Green17
namespace PrefixHitting

@[expose] def chargesNeighborhoods {A : Type*} [TopologicalSpace A] [MeasurableSpace A]
    (μ : Measure A) (a : A) : Prop :=
  ∀ U : Set A, IsOpen U → a ∈ U → 0 < μ U

theorem chargesNeighborhoods_of_openPos {A : Type*} [TopologicalSpace A] [MeasurableSpace A]
    (μ : Measure A) [μ.IsOpenPosMeasure] (a : A) : chargesNeighborhoods μ a :=
  fun U hU ha => hU.measure_pos μ ⟨a,ha⟩

theorem chargesNeighborhoods_map {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [MeasurableSpace A] [MeasurableSpace B] [BorelSpace B]
    (μ : Measure A) (f : A → B) (hm : Measurable f) (hf : Continuous f)
    (a : A) (ha : chargesNeighborhoods μ a) :
    chargesNeighborhoods (μ.map f) (f a) := by
  intro V hV hv
  rw [Measure.map_apply hm hV.measurableSet]
  exact ha _ (hV.preimage hf) hv

theorem chargesNeighborhoods_prod {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [MeasurableSpace A] [MeasurableSpace B] [BorelSpace A] [BorelSpace B]
    (μ : Measure A) (ν : Measure B) [SFinite ν] (a : A) (b : B)
    (ha : chargesNeighborhoods μ a) (hb : chargesNeighborhoods ν b) :
    chargesNeighborhoods (μ.prod ν) (a,b) := by
  intro U hU hmem
  have hU' : U ∈ 𝓝 (a,b) := hU.mem_nhds hmem
  rw [nhds_prod_eq] at hU'
  obtain ⟨s,hs,t,ht,hst⟩ := Filter.mem_prod_iff.mp hU'
  obtain ⟨s',hs's,hs'o,hs'a⟩ := mem_nhds_iff.mp hs
  obtain ⟨t',ht't,ht'o,ht'b⟩ := mem_nhds_iff.mp ht
  have hsub : s' ×ˢ t' ⊆ U := (Set.prod_mono hs's ht't).trans hst
  apply lt_of_lt_of_le _ (measure_mono hsub)
  rw [Measure.prod_prod]
  exact ENNReal.mul_pos (ha s' hs'o hs'a).ne' (hb t' ht'o ht'b).ne'

theorem triple_zero_neighborhood {G : Type*} [Zero G] [TopologicalSpace G] [MeasurableSpace G]
    (ν : Measure (G × G × G)) (hν : chargesNeighborhoods ν (0,0,0)) :
    ∀ V : Set G, IsOpen V → 0 ∈ V → 0 < ν (V ×ˢ (V ×ˢ V)) :=
  fun _ hV hv => hν _ (hV.prod (hV.prod hV)) ⟨hv,hv,hv⟩

#print axioms chargesNeighborhoods_prod
end PrefixHitting
end Green17
