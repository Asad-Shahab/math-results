module
public import Green17.IndependentPrefixHitting
public import Mathlib.MeasureTheory.Measure.Restrict

public section
open MeasureTheory Set Filter
namespace Green17.PrefixHitting

variable {P : ℕ → Type*} [∀ n, MeasurableSpace (P n)]
variable (r : ∀ n l, n ≤ l → P l → P n)

@[expose] def compatibleHeadPaths : Set (∀ n, P n) :=
  {p | ∀ n l (h : n ≤ l), r n l h (p l) = p n}

@[expose] def compatibleHead (n : ℕ) (p : compatibleHeadPaths r) : P n := p.val n

theorem measurable_compatibleHead (n : ℕ) : Measurable (compatibleHead r n) :=
  (measurable_pi_apply n).comp measurable_subtype_coe

theorem measurableSet_compatibleHeadPaths [∀ n, MeasurableEq (P n)]
    (hr : ∀ n l h, Measurable (r n l h)) : MeasurableSet (compatibleHeadPaths r) := by
  classical
  unfold compatibleHeadPaths
  have h (n l : ℕ) : MeasurableSet {p : (∀ n, P n) | ∀ h : n ≤ l, r n l h (p l) = p n} := by
    by_cases hnl : n ≤ l
    · have he : {p : (∀ n, P n) | ∀ h : n ≤ l, r n l h (p l) = p n} =
        {p : (∀ n, P n) | r n l hnl (p l) = p n} := by
        ext p
        exact ⟨fun h => h hnl,fun h _ => h⟩
      rw [he]
      exact measurableSet_eq_fun ((hr n l hnl).comp (measurable_pi_apply l)) (measurable_pi_apply n)
    · have he : {p : (∀ n, P n) | ∀ h : n ≤ l, r n l h (p l) = p n} = univ := by
        ext p
        exact ⟨fun _ => mem_univ _,fun _ hp => (hnl hp).elim⟩
      rw [he]
      exact MeasurableSet.univ
  have he : {p : (∀ n, P n) | ∀ n l (h : n ≤ l), r n l h (p l) = p n} =
      ⋂ n, ⋂ l, {p : (∀ n, P n) | ∀ h : n ≤ l, r n l h (p l) = p n} := by
    ext p
    simp only [mem_iInter, mem_setOf_eq]
  rw [he]
  exact MeasurableSet.iInter (fun n => MeasurableSet.iInter (h n))

/-- Restrict to paths with the almost-sure finite transition identities.
Their canonical prefix observations form an exhausting exact filtration. -/
@[expose] def compatibleHeadFiltration (hr : ∀ n l h, Measurable (r n l h)) :
    Filtration ℕ (inferInstance : MeasurableSpace (compatibleHeadPaths r)) where
  seq n := MeasurableSpace.comap (compatibleHead r n) inferInstance
  mono' := by
    intro n l h B hB
    obtain ⟨B,hB,rfl⟩ := hB
    refine ⟨(r n l h) ⁻¹' B, hr n l h hB,?_⟩
    ext p
    change r n l h (p.val l) ∈ B ↔ p.val n ∈ B
    rw [p.property n l h]
  le' n := (measurable_compatibleHead r n).comap_le

theorem compatibleHeadFiltration_exhausts (hr : ∀ n l h, Measurable (r n l h)) :
    (⨆ n, compatibleHeadFiltration r hr n) = (inferInstance : MeasurableSpace (compatibleHeadPaths r)) := by
  change (⨆ n, MeasurableSpace.comap (compatibleHead r n) inferInstance) =
    MeasurableSpace.comap (Subtype.val : compatibleHeadPaths r → (∀ n, P n)) inferInstance
  rw [MeasurableSpace.comap_process_pi]
  rfl

/-- A measure supported on compatible paths may be moved to the subtype
without changing any pushforward on the unconstrained path space. -/
theorem map_compatiblePath_comap [∀ n, MeasurableEq (P n)]
    (hr : ∀ n l h, Measurable (r n l h)) (μ : Measure (∀ n, P n))
    (hμ : ∀ᵐ x ∂μ, x ∈ compatibleHeadPaths r) :
    (μ.comap (Subtype.val : compatibleHeadPaths r → (∀ n, P n))).map Subtype.val = μ := by
  rw [(MeasurableEmbedding.subtype_coe (measurableSet_compatibleHeadPaths r hr)).map_comap, Subtype.range_coe,
    Measure.restrict_eq_self_of_ae_mem hμ]

/-- It is enough to check one finite head at a time to identify the
probability on the compatible path space. -/
theorem compatibleHead_measure_ext (hr : ∀ n l h, Measurable (r n l h))
    (μ ν : Measure (compatibleHeadPaths r)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ n, μ.map (compatibleHead r n) = ν.map (compatibleHead r n)) : μ = ν := by
  let F := compatibleHeadFiltration r hr
  let C : Set (Set (compatibleHeadPaths r)) := ⋃ n, {B | MeasurableSet[F n] B}
  have hgen : (inferInstance : MeasurableSpace (compatibleHeadPaths r)) = MeasurableSpace.generateFrom C := by
    rw [show MeasurableSpace.generateFrom C = ⨆ n, F n from
      MeasurableSpace.generateFrom_iUnion_measurableSet F]
    exact (compatibleHeadFiltration_exhausts r hr).symm
  have hC : IsPiSystem C := by
    intro B hB S hS _
    obtain ⟨n,hn⟩ := mem_iUnion.mp hB
    obtain ⟨l,hl⟩ := mem_iUnion.mp hS
    exact mem_iUnion.mpr ⟨max n l, (F.mono (Nat.le_max_left n l) _ hn).inter
      (F.mono (Nat.le_max_right n l) _ hl)⟩
  refine Measure.ext_of_generateFrom_of_iUnion C (fun _ => univ) hgen hC ?_
    (fun _ => mem_iUnion.mpr ⟨0,(MeasurableSet.univ : MeasurableSet[F 0] univ)⟩)
    (fun _ => measure_ne_top μ _) ?_
  · ext x
    exact iff_true_intro (mem_iUnion.mpr ⟨0,mem_univ x⟩)
  · intro B hB
    obtain ⟨n,hn⟩ := mem_iUnion.mp hB
    obtain ⟨S,hS,rfl⟩ := hn
    rw [← Measure.map_apply (measurable_compatibleHead r n) hS,h n,
      Measure.map_apply (measurable_compatibleHead r n) hS]

/-- Lift a measurable random element to the conull compatible subtype;
only paths in a null exceptional set are changed. -/
theorem exists_compatibleHeadLift {Ω : Type*} [MeasurableSpace Ω]
    [∀ n, MeasurableEq (P n)] (hr : ∀ n l h, Measurable (r n l h))
    (ν : Measure Ω) (x : Ω → (∀ n, P n)) (hx : Measurable x)
    (x₀ : compatibleHeadPaths r) (ha : ∀ᵐ ω ∂ν, x ω ∈ compatibleHeadPaths r) :
    ∃ y : Ω → compatibleHeadPaths r, Measurable y ∧
      (Subtype.val ∘ y) =ᵐ[ν] x := by
  classical
  let B := x ⁻¹' compatibleHeadPaths r
  let z : Ω → (∀ n, P n) := B.piecewise x (fun _ => x₀.val)
  have hB : MeasurableSet B := hx (measurableSet_compatibleHeadPaths r hr)
  have hz : Measurable z := Measurable.piecewise hB hx measurable_const
  have hz' (ω : Ω) : z ω ∈ compatibleHeadPaths r := by
    by_cases hw : ω ∈ B
    · rw [show z ω = x ω from piecewise_eq_of_mem B _ _ hw]
      exact hw
    · rw [show z ω = x₀.val from piecewise_eq_of_notMem B _ _ hw]
      exact x₀.property
  refine ⟨fun ω => ⟨z ω,hz' ω⟩,hz.subtype_mk,?_⟩
  filter_upwards [ha] with ω hω
  change z ω = x ω
  exact piecewise_eq_of_mem B x (fun _ => x₀.val) hω

#print axioms exists_compatibleHeadLift
#print axioms compatibleHead_measure_ext
#print axioms compatibleHeadFiltration_exhausts
#print axioms map_compatiblePath_comap
end Green17.PrefixHitting
