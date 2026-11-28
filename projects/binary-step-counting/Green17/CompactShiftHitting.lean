module
public import Green17.PrefixHitting
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Compactness.Compact

/-! Compact approximation gives a uniform neighborhood of shifts on which
three translates of the same positive set still intersect in positive measure. -/
public section
open MeasureTheory Set
open scoped ENNReal Topology
namespace Green17
namespace PrefixHitting

theorem exists_good_shift_neighborhood
    {G : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [T2Space G] [MeasurableSpace G] [BorelSpace G] [MeasurableAdd₂ G]
    (ν : Measure G) [ν.IsAddLeftInvariant] [ν.InnerRegular] [IsLocallyFiniteMeasure ν]
    (B : Set G) (hB : MeasurableSet B) (hpos : 0 < ν B) :
    ∃ V : Set G, IsOpen V ∧ 0 ∈ V ∧
      ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V,
        0 < ν (((a + ·) ⁻¹' B) ∩ ((b + ·) ⁻¹' B) ∩ ((c + ·) ⁻¹' B)) := by
  obtain ⟨K,hKB,hK,hKpos⟩ := hB.exists_lt_isCompact (r := 0) hpos
  have hKtop : ν K ≠ ∞ := hK.measure_lt_top.ne
  have hKmeas : MeasurableSet K := hK.isClosed.measurableSet
  have hKreal : 0 < ν.real K := ENNReal.toReal_pos hKpos.ne' hKtop
  let r := ENNReal.ofReal (ν.real K/4)
  have hr : r ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  obtain ⟨U,hKU,hU,hUval⟩ := hK.exists_isOpen_lt_add (μ := ν) hr
  have hUtop : ν U ≠ ∞ := (hUval.trans_le le_top).ne
  have hUr : ν.real U < ν.real K + ν.real K/4 := by
    have hu : (ν K+r) ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hKtop,ENNReal.ofReal_ne_top⟩
    have h := (ENNReal.toReal_lt_toReal hUtop hu).2 hUval
    rw [ENNReal.toReal_add hKtop ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)] at h
    exact h
  have hdiff : ν.real (U \ K) ≤ ν.real K/4 := by
    have h := measureReal_sdiff_add_inter (μ := ν) hKmeas hUtop (s := U)
    rw [inter_eq_right.mpr hKU] at h
    linarith
  have hopen : IsOpen ((fun p : G × G => p.1 + p.2) ⁻¹' U) :=
    hU.preimage (continuous_fst.add continuous_snd)
  have hU0 : ({0} : Set G) ×ˢ K ⊆ (fun p : G × G => p.1+p.2) ⁻¹' U := by
    rintro ⟨a,k⟩ ⟨ha,hk⟩
    change a = 0 at ha
    subst a
    simpa using hKU hk
  obtain ⟨V,W,hV,_,hV0,hKW,hVW⟩ := generalized_tube_lemma isCompact_singleton hK hopen hU0
  refine ⟨V,hV,hV0 (by simp),?_⟩
  intro a ha b hb c hc
  let S (v : G) := (v + ·) ⁻¹' K
  have hLoss (v : G) (hv : v ∈ V) : ν.real (K \ S v) ≤ ν.real K/4 := by
    have hs : K \ S v ⊆ (v + ·) ⁻¹' (U \ K) := by
      intro x hx
      exact ⟨hVW (show (v,x) ∈ V ×ˢ W from ⟨hv,hKW hx.1⟩),hx.2⟩
    have htop : ν ((v + ·) ⁻¹' (U \ K)) ≠ ∞ := by
      rw [measure_preimage_add]
      exact measure_ne_top_of_subset sdiff_subset hUtop
    have hh := (measureReal_mono (μ := ν) hs htop)
    rw [show ν.real ((v + ·) ⁻¹' (U \ K)) = ν.real (U \ K) from
      congrArg ENNReal.toReal (measure_preimage_add ν v _)] at hh
    exact hh.trans hdiff
  let ν' := ν.restrict K
  let : IsFiniteMeasure ν' := ⟨by simpa [ν'] using hK.measure_lt_top (μ := ν)⟩
  have hp : 0 < ν'.real univ := by
    simpa [ν',Measure.real] using hKreal
  have hS (v : G) : MeasurableSet (S v) :=
    ((continuous_const.add continuous_id).measurable) hKmeas
  have hRest (v : G) (hv : v ∈ V) : ν'.real (univ \ S v) ≤ ν'.real univ/4 := by
    have he : (univ \ S v) ∩ K = K \ S v := by ext x; simp [and_comm]
    have hma : MeasurableSet (univ \ S v) := MeasurableSet.univ.diff (hS v)
    unfold ν'
    rw [measureReal_restrict_apply hma,he,measureReal_restrict_apply MeasurableSet.univ,univ_inter]
    exact hLoss v hv
  have hpos' := measureReal_three_accepts_pos ν' univ (S a) (S b) (S c)
    hp (hRest a ha) (hRest b hb) (hRest c hc)
  have hh := ENNReal.toReal_pos_iff.mp hpos' |>.1
  exact hh.trans_le ((Measure.restrict_le_self (μ := ν) (s := K) (S a ∩ S b ∩ S c)) |>.trans (measure_mono (by
    intro z hz
    exact ⟨⟨hKB hz.1.1,hKB hz.1.2⟩,hKB hz.2⟩)))

/-- One common draw with positive density and independent residual shifts
whose joint law charges every neighborhood of zero gives same-set hitting. -/
theorem sameSetHit_common_add
    {G : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [T2Space G] [MeasurableSpace G] [BorelSpace G] [MeasurableAdd₂ G]
    (μ γ : Measure G) [μ.IsAddLeftInvariant] [μ.InnerRegular] [IsLocallyFiniteMeasure μ]
    [IsProbabilityMeasure γ]
    (ξ : Measure (G × G × G)) [IsProbabilityMeasure ξ]
    (hac : μ ≪ γ)
    (hzero : ∀ V : Set G, IsOpen V → 0 ∈ V → 0 < ξ (V ×ˢ (V ×ˢ V)))
    (B : Set G) (hB : MeasurableSet B) (hpos : 0 < γ B)
    (hrev : γ ≪ μ) :
    0 < (γ.prod ξ) {q | q.2.1+q.1 ∈ B ∧ q.2.2.1+q.1 ∈ B ∧ q.2.2.2+q.1 ∈ B} := by
  have hmpos : 0 < μ B := by
    by_contra! h
    exact hpos.ne' (hrev (nonpos_iff_eq_zero.mp h))
  obtain ⟨V,hV,hV0,hVhit⟩ := exists_good_shift_neighborhood μ B hB hmpos
  let A : Set (G × (G × G × G)) :=
    {q | q.2.1+q.1 ∈ B ∧ q.2.2.1+q.1 ∈ B ∧ q.2.2.2+q.1 ∈ B}
  have hA : MeasurableSet A := by
    change MeasurableSet
      (((fun q : G × (G × G × G) => q.2.1+q.1) ⁻¹' B) ∩
        (((fun q : G × (G × G × G) => q.2.2.1+q.1) ⁻¹' B) ∩
        ((fun q : G × (G × G × G) => q.2.2.2+q.1) ⁻¹' B)))
    exact (hB.preimage (by fun_prop)).inter ((hB.preimage (by fun_prop)).inter (hB.preimage (by fun_prop)))
  rw [show {q : G × (G × G × G) | _} = A from rfl, Measure.prod_apply_symm hA]
  let J (s : G × G × G) := γ ((fun x : G => (x,s)) ⁻¹' A)
  have hJ : Measurable J := measurable_measure_prodMk_right hA
  rw [lintegral_pos_iff_support hJ]
  refine (hzero V hV hV0).trans_le (measure_mono ?_)
  intro s hs
  have H := hVhit s.1 hs.1 s.2.1 hs.2.1 s.2.2 hs.2.2
  have He : ((fun x : G => (x,s)) ⁻¹' A) =
      ((s.1+·) ⁻¹' B) ∩ ((s.2.1+·) ⁻¹' B) ∩ ((s.2.2+·) ⁻¹' B) := by
    ext x
    simp only [A,mem_preimage,mem_inter_iff,mem_ofPred_eq]
    tauto
  change J s ≠ 0
  intro he
  exact H.ne' (He ▸ hac he)

#print axioms sameSetHit_common_add
#print axioms exists_good_shift_neighborhood
end PrefixHitting
end Green17
