module
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

public section
open MeasureTheory ProbabilityTheory
namespace Green17.PrefixHitting

set_option backward.isDefEq.respectTransparency false

universe u

@[expose] abbrev FiniteGroupType {m : ℕ} (F T : Type u) : Fin m ⊕ Unit → Type u
  | .inl _ => F
  | .inr _ => T

instance finiteGroupMeasurable {m : ℕ} (F T : Type u) [MeasurableSpace F] [MeasurableSpace T]
    : ∀ i : Fin m ⊕ Unit, MeasurableSpace (FiniteGroupType F T i)
  | .inl _ => inferInstanceAs (MeasurableSpace F)
  | .inr _ => inferInstanceAs (MeasurableSpace T)

@[expose] def finiteGroupRead {Ω : Type*} {F T : Type u} {m : ℕ}
    (X : Fin m → Ω → F) (Y : Ω → T) : ∀ i : Fin m ⊕ Unit, Ω → FiniteGroupType F T i
  | .inl j => X j
  | .inr _ => Y

/-- One finite distinguished family and its arbitrarily large residual
group factor as a finite product and one residual law. -/
theorem finiteGroup_productLaw {Ω : Type*} {F T : Type u} [MeasurableSpace Ω] [MeasurableSpace F]
    [MeasurableSpace T] {m : ℕ} (ν : Measure Ω) [IsProbabilityMeasure ν]
    (X : Fin m → Ω → F) (Y : Ω → T)
    (hX : ∀ i, Measurable (X i)) (hY : Measurable Y)
    (hI : iIndepFun (finiteGroupRead X Y) ν) :
    ν.map (fun x => ((fun j => X j x),Y x)) =
      (Measure.pi (fun j => ν.map (X j))).prod (ν.map Y) := by
  let E : Fin m ⊕ Unit → Type u := FiniteGroupType F T
  let f := finiteGroupRead X Y
  have hf (i : Fin m ⊕ Unit) : Measurable (f i) := by cases i with
    | inl j => exact hX j
    | inr _ => exact hY
  have hI' : iIndepFun f ν := hI
  let μ (i : Fin m ⊕ Unit) := ν.map (f i)
  have hμ (i : Fin m ⊕ Unit) : IsProbabilityMeasure (μ i) :=
    (Measure.isProbabilityMeasure_map_iff (hf i).aemeasurable).mpr inferInstance
  have hpush : ν.map (fun x i => f i x) = Measure.pi μ :=
    hI'.map_fun_eq_pi_map (fun i => (hf i).aemeasurable)
  let e := MeasurableEquiv.sumPiEquivProdPi E
  let q : ((Fin m → F) × (Unit → T)) → ((Fin m → F) × T) := Prod.map id (fun x => x ())
  have hq : Measurable q := measurable_fst.prodMk ((measurable_pi_apply ()).comp measurable_snd)
  have he := measurePreserving_sumPiEquivProdPi μ
  have hf' : Measurable (fun x i => f i x) := Measurable.of_eval hf
  have heq : ν.map (q ∘ e ∘ (fun x i => f i x)) =
      (Measure.pi (fun j => ν.map (X j))).prod ((Measure.pi (fun _ : Unit => ν.map Y)).map (fun z => z ())) := by
    rw [← Measure.map_map hq (e.measurable.comp hf'),
      ← Measure.map_map e.measurable hf',hpush,he.map_eq]
    change (((Measure.pi (fun j : Fin m => ν.map (X j))).prod
      (Measure.pi (fun _ : Unit => ν.map Y))).map q) = _
    rw [show q = Prod.map id (fun z : Unit → T => z ()) from rfl,
      ← Measure.map_prod_map _ _ measurable_id (measurable_pi_apply ()),Measure.map_id]
  have hprob : IsProbabilityMeasure (ν.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  rw [(measurePreserving_eval (fun _ : Unit => ν.map Y) ()).map_eq] at heq
  exact heq

#print axioms finiteGroup_productLaw
end Green17.PrefixHitting
