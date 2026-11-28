module
public import Green17.IndependentPrefixHitting

public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
namespace Green17.PrefixHitting

/-- Only the observed event, not every coordinate of the ambient marginal,
needs to be reconstructed from each independent head/tail split. -/
theorem sameSetHit_of_independent_observations
    {M Ω : Type*} [mM : MeasurableSpace M] [mΩ : MeasurableSpace Ω]
    (μ : Measure M) [IsProbabilityMeasure μ] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (F : Filtration ℕ mM) (J : Filtration ℕ mΩ) (hF : (⨆ n, F n) = mM)
    (X : Fin 3 → Ω → M) (hXm : ∀ j, MeasurePreserving (X j) ν μ)
    (P T H : ℕ → Type*) [∀ n, MeasurableSpace (P n)] [∀ n, MeasurableSpace (T n)]
    [∀ n, MeasurableSpace (H n)]
    (p : ∀ n, M → P n) (t : ∀ n, M → T n) (q : ∀ n, Ω → H n)
    (hp : ∀ n, Measurable (p n)) (ht : ∀ n, Measurable (t n)) (hq : ∀ n, Measurable (q n))
    (hFp : ∀ n, F n = MeasurableSpace.comap (p n) inferInstance)
    (hJq : ∀ n, J n = MeasurableSpace.comap (q n) inferInstance)
    (s : ∀ n, Fin 3 → H n → P n) (hs : ∀ n j, Measurable (s n j))
    (hsel : ∀ n j, (p n) ∘ X j = (s n j) ∘ q n)
    (hmarg : ∀ n, IndepFun (p n) (t n) μ) (hjoint : ∀ n j, IndepFun (q n) ((t n) ∘ X j) ν)
    (hHit : ∀ n B, MeasurableSet[F n] B → 0 < μ B →
      0 < ν (X 0 ⁻¹' B ∩ X 1 ⁻¹' B ∩ X 2 ⁻¹' B))
    (D : Set M) (hD : MeasurableSet D) (hpos : 0 < μ D)
    (V : ∀ n, Set (P n × T n)) (hV : ∀ n, MeasurableSet (V n))
    (hrec : ∀ n, ∀ᵐ x ∂μ, (p n x,t n x) ∈ V n ↔ x ∈ D) :
    0 < ν (X 0 ⁻¹' D ∩ X 1 ⁻¹' D ∩ X 2 ⁻¹' D) := by
  refine sameSetHit_of_prefix_conditionals μ ν F J hF X (fun j => (hXm j).measurable)
    ?_ hHit D hD hpos ?_
  · intro n j
    rw [hFp,hJq]
    intro B hB
    obtain ⟨B,hB,rfl⟩ := hB
    refine ⟨(s n j) ⁻¹' B, hs n j hB, ?_⟩
    change (s n j ∘ q n) ⁻¹' B = (p n ∘ X j) ⁻¹' B
    rw [hsel]
  · intro n j
    rw [hFp,hJq]
    let f := Dᶜ.indicator (fun _ : M => (1:ℝ))
    let g := (V n)ᶜ.indicator (fun _ => (1:ℝ))
    have hf : Integrable f μ := (integrable_const _).indicator hD.compl
    have hg : StronglyMeasurable g :=
      (measurable_const.indicator ((hV n).compl)).stronglyMeasurable
    have he : (fun x => g (p n x,t n x)) =ᵐ[μ] f := by
      filter_upwards [hrec n] with x hx
      classical
      simp [g,f,Set.indicator_apply,hx]
    have he' := ae_of_ae_map (hXm j).measurable.aemeasurable (by rwa [(hXm j).map_eq] :
      ∀ᵐ x ∂ν.map (X j), g (p n x,t n x) = f x)
    have h := condExp_jointHead_eq_marginal ν μ (X j) (hXm j) (q n) (hq n)
      (p n) (hp n) (t n) (ht n) (s n j) (hs n j) (hsel n j) (hmarg n) (hjoint n j)
      g hg (hf.congr he.symm)
    have hL : (fun x => g (p n (X j x),t n (X j x))) =ᵐ[ν]
        (X j ⁻¹' Dᶜ).indicator (fun _ => (1:ℝ)) := by
      filter_upwards [he'] with x hx
      classical
      simpa [f, Set.indicator_apply] using hx
    have hR := ae_of_ae_map (hXm j).measurable.aemeasurable
      (show ∀ᵐ x ∂ν.map (X j), (μ[(fun x => g (p n x,t n x)) | MeasurableSpace.comap (p n) inferInstance]) x =
        (μ[f | MeasurableSpace.comap (p n) inferInstance]) x by
        rw [(hXm j).map_eq]
        exact condExp_congr_ae he)
    exact (condExp_congr_ae hL.symm).trans (h.trans hR)

#print axioms sameSetHit_of_independent_observations
end Green17.PrefixHitting
