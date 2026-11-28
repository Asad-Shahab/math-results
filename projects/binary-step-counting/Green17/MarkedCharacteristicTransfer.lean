module
public import Green17.CharacteristicModelReconstruction
public import Green17.PositiveTerminalCounts
public import Mathlib.MeasureTheory.Function.FactorsThrough

public section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace Green17.CharacteristicModel
open Green17.PrefixHitting

/-- The limiting density test forgets the mark. Positive same-set hitting of
the unmarked feature law then makes the limiting table count positive. -/
theorem marked_characteristic_count_pos {X : Type*} [MeasurableSpace X]
    {Y : ℕ → Type*} [∀ n, Fintype (Y n)] [∀ n, MeasurableSpace (Y n)]
    [∀ n, MeasurableSingletonClass (Y n)]
    (μ : Measure (X × Bool)) [IsProbabilityMeasure μ]
    (ν : Measure (Fin 3 → X × Bool)) [IsProbabilityMeasure ν]
    (hRole : ∀ j, ν.map (fun z => z j) = μ)
    (a : ∀ n, X → Y n) (ha : ∀ n, Measurable (a n))
    (π : ∀ n, Y (n+1) → Y n) (hπ : ∀ n, Measurable (π n))
    (hcoh : ∀ n x, π n (a (n+1) x) = a n x)
    (hHit : ∀ Q : Set X, MeasurableSet Q → 0 < (μ.map Prod.fst) Q →
      0 < ν {z | ∀ j, (z j).1 ∈ Q})
    (hpos : 0 < μ.real (Prod.snd ⁻¹' ({true} : Set Bool))) :
    ∃ L : ℝ, 0 < L ∧
      Tendsto (fun n => ∫ z,
        modelCellMean μ (a n ∘ Prod.fst) (Prod.snd ⁻¹' ({true} : Set Bool)) (a n (z 0).1) *
        modelCellMean μ (a n ∘ Prod.fst) (Prod.snd ⁻¹' ({true} : Set Bool)) (a n (z 1).1) *
        modelCellMean μ (a n ∘ Prod.fst) (Prod.snd ⁻¹' ({true} : Set Bool)) (a n (z 2).1) ∂ν)
      atTop (𝓝 L) := by
  let mark : Set (X × Bool) := Prod.snd ⁻¹' ({true} : Set Bool)
  have hmark : MeasurableSet mark := measurable_snd (measurableSet_singleton _)
  let b := fun n => a n ∘ (Prod.fst : X × Bool → X)
  have hb (n : ℕ) : Measurable (b n) := (ha n).comp measurable_fst
  let F := labelFiltration b hb π hπ (fun n x => hcoh n x.1)
  let g := μ[mark.indicator (fun _ => (1:ℝ)) | ⨆ n, F n]
  obtain ⟨hgm,hg01,hgint,hlim⟩ := nested_modelCellMean_three_role_limit μ ν mark hmark
    b hb π hπ (fun n x => hcoh n x.1) (fun z => z 0) (fun z => z 1) (fun z => z 2)
    (measurable_pi_apply 0) (measurable_pi_apply 1) (measurable_pi_apply 2) (hRole 0) (hRole 1) (hRole 2)
  have hle : (⨆ n, F n) ≤ MeasurableSpace.comap (Prod.fst : X × Bool → X) inferInstance := by
    apply iSup_le
    intro n
    change MeasurableSpace.comap (b n) inferInstance ≤ _
    unfold b
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (ha n).comap_le
  have hgm' : StronglyMeasurable[MeasurableSpace.comap (Prod.fst : X × Bool → X) inferInstance] g :=
    StronglyMeasurable.mono hgm hle
  obtain ⟨f,hf,hfEq⟩ := hgm'.exists_eq_measurable_comp
  let c (x : X) := max 0 (min 1 (f x))
  have hc : Measurable c := measurable_const.max (measurable_const.min hf.measurable)
  have hc01 (x : X) : c x ∈ Set.Icc (0:ℝ) 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  have he : (c ∘ Prod.fst : X × Bool → ℝ) =ᵐ[μ] g := by
    filter_upwards [hg01] with z hz
    change c z.1 = g z
    have hge : g z = f z.1 := congrFun hfEq z
    change 0 ≤ g z ∧ g z ≤ 1 at hz
    change max 0 (min 1 (f z.1)) = g z
    rw [← hge,min_eq_right hz.2,max_eq_right hz.1]
  have : IsProbabilityMeasure (μ.map (Prod.fst : X × Bool → X)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have hμc : 0 < ∫ x, c x ∂μ.map Prod.fst := by
    rw [integral_map measurable_fst.aemeasurable hc.aestronglyMeasurable]
    exact (integral_congr_ae he).trans hgint ▸ hpos
  have hνc := tripleIntegral_pos_of_sameSet (μ.map Prod.fst) ν
    (fun j x => (x j).1) (fun j => measurable_fst.comp (measurable_pi_apply j)) hHit c hc hc01 hμc
  have hpull (j : Fin 3) : ∀ᵐ z ∂ν, c (z j).1 = g (z j) := by
    have H : ∀ᵐ z ∂ν.map (fun x => x j), c z.1 = g z := by
      rw [hRole j]
      exact he
    exact ae_of_ae_map (measurable_pi_apply j).aemeasurable H
  have hInt : (∫ z, c (z 0).1 * c (z 1).1 * c (z 2).1 ∂ν) =
      ∫ z, g (z 0) * g (z 1) * g (z 2) ∂ν := by
    apply integral_congr_ae
    filter_upwards [hpull 0,hpull 1,hpull 2] with z h0 h1 h2
    rw [h0,h1,h2]
  exact ⟨_,hInt ▸ hνc,hlim⟩

/-- An identified unmarked joint law is enough to transfer hitting.
The mark need not be modeled on the terminal probability space. -/
theorem marked_hitting_from_unmarkedLaw {X A Ω : Type*}
    [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace Ω]
    (μ : Measure (X × Bool)) (ν : Measure (Fin 3 → X × Bool))
    (α : Measure A) (η : Measure Ω)
    (Y : Fin 3 → Ω → A) (hY : ∀ j, Measurable (Y j))
    (f : A → X) (hf : Measurable f)
    (hμ : α.map f = μ.map Prod.fst)
    (hν : η.map (fun z j => f (Y j z)) = ν.map (fun z j => (z j).1))
    (hHit : ∀ Q : Set A, MeasurableSet Q → 0 < α Q → 0 < η {z | ∀ j, Y j z ∈ Q})
    (Q : Set X) (hQ : MeasurableSet Q) (hp : 0 < (μ.map Prod.fst) Q) :
    0 < ν {z | ∀ j, (z j).1 ∈ Q} := by
  have hα : 0 < α (f ⁻¹' Q) := by
    rw [← Measure.map_apply hf hQ,hμ]
    exact hp
  let E := {x : Fin 3 → X | ∀ j, x j ∈ Q}
  have hE : MeasurableSet E := by
    have he : E = ⋂ j : Fin 3, (fun z : Fin 3 → X => z j) ⁻¹' Q := by
      ext x
      simp [E]
    rw [he]
    exact MeasurableSet.iInter fun _ => measurable_pi_apply _ hQ
  have h1 : Measurable (fun (z : Ω) j => f (Y j z)) :=
    Measurable.of_eval fun j => hf.comp (hY j)
  have h2 : Measurable (fun (z : Fin 3 → X × Bool) j => (z j).1) :=
    Measurable.of_eval fun j => measurable_fst.comp (measurable_pi_apply j)
  change 0 < ν ((fun z j => (z j).1) ⁻¹' E)
  rw [← Measure.map_apply h2 hE,← hν,Measure.map_apply h1 hE]
  exact hHit (f ⁻¹' Q) (hf hQ) hα

#print axioms marked_hitting_from_unmarkedLaw
#print axioms marked_characteristic_count_pos
end Green17.CharacteristicModel
