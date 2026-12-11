module
public import Green17.CharacteristicTableEnergy
public import Green17.CharacteristicNested
public import Green17.ShiftedCharacteristicGain

/-! Lift checked finite refinements to energies of compatible limit tables. -/
public section
open scoped BigOperators Topology
namespace Green17.CharacteristicRefinement
open Green17 Filter FiniteFactorEnergy CharacteristicQuantization
open Classical

structure TableLimit {ι Y : Type*} (l : Filter ι) {X : ι → Type*} [∀ i, Fintype (X i)]
    (w f : ∀ i, X i → ℝ) (a : ∀ i, X i → Y) where
  masses : Y → ℝ
  moments : Y → ℝ
  mass_tendsto : ∀ y, Tendsto (fun i => cellMass (w i) (a i) y) l (𝓝 (masses y))
  moment_tendsto : ∀ y, Tendsto (fun i => cellMoment (w i) (f i) (a i) y) l (𝓝 (moments y))

@[expose] noncomputable def TableLimit.energy {ι Y : Type*} [Fintype Y] {l : Filter ι}
    {X : ι → Type*} [∀ i, Fintype (X i)] {w f : ∀ i, X i → ℝ} {a : ∀ i, X i → Y}
    (T : TableLimit l w f a) : ℝ :=
  ∑ y, (T.moments y)^2/(T.masses y)

theorem TableLimit.tendsto_energy {ι Y : Type*} [Fintype Y] {l : Filter ι}
    {X : ι → Type*} [∀ i, Fintype (X i)] {w f : ∀ i, X i → ℝ} {a : ∀ i, X i → Y}
    (T : TableLimit l w f a) (hw : ∀ i x, 0 ≤ w i x)
    (hf0 : ∀ i x, 0 ≤ f i x) (hf1 : ∀ i x, f i x ≤ 1) :
    Tendsto (fun i => factorEnergy (w i) (f i) (a i)) l (𝓝 T.energy) :=
  tendsto_factorEnergy_of_tables w f a hw hf0 hf1 T.masses T.moments T.mass_tendsto T.moment_tendsto

theorem TableLimit.energy_mem {ι Y : Type*} [Fintype Y] {l : Filter ι} [l.NeBot]
    {X : ι → Type*} [∀ i, Fintype (X i)] {w f : ∀ i, X i → ℝ} {a : ∀ i, X i → Y}
    (T : TableLimit l w f a) (hw : ∀ i x, 0 ≤ w i x) (hw1 : ∀ i, ∑ x, w i x = 1)
    (hf0 : ∀ i x, 0 ≤ f i x) (hf1 : ∀ i x, f i x ≤ 1) :
    0 ≤ T.energy ∧ T.energy ≤ 1 := by
  have H := T.tendsto_energy hw hf0 hf1
  have h i := factorEnergy_mem (w i) (f i) (a i) (hw i) (hw1 i) (hf0 i) (hf1 i)
  exact ⟨le_of_tendsto_of_tendsto tendsto_const_nhds H (.of_forall fun i => (h i).1),
    le_of_tendsto_of_tendsto H tendsto_const_nhds (.of_forall fun i => (h i).2)⟩

/-- On a nontrivial filter it suffices to have the finite energy increment
eventually. Both tables use compatible cell labels fixed over the filter. -/
theorem TableLimit.gain_of_eventual {ι Y Z : Type*} [Fintype Y] [Fintype Z]
    {l : Filter ι} [l.NeBot] {X : ι → Type*} [∀ i, Fintype (X i)]
    {w f : ∀ i, X i → ℝ} {a : ∀ i, X i → Y} {b : ∀ i, X i → Z}
    (old : TableLimit l w f a) (new : TableLimit l w f b)
    (hw : ∀ i x, 0 ≤ w i x) (hf0 : ∀ i x, 0 ≤ f i x) (hf1 : ∀ i x, f i x ≤ 1) (c : ℝ)
    (h : ∀ᶠ i in l, factorEnergy (w i) (f i) (a i)+c ≤ factorEnergy (w i) (f i) (b i)) :
    old.energy+c ≤ new.energy := by
  exact le_of_tendsto_of_tendsto ((old.tendsto_energy hw hf0 hf1).add tendsto_const_nhds)
    (new.tendsto_energy hw hf0 hf1) h

/-- Select the same cutoff and offsets at every index, after choosing the
witness sequence. The resulting shifted finite gain survives the limit if
the old and refined cell tables converge. -/
theorem TableLimit.shifted_gain {ι Y : Type*} [Fintype Y] {l : Filter ι} [l.NeBot]
    {X : ι → Type*} [∀ i, Fintype (X i)]
    {w f : ∀ i, X i → ℝ} {a : ∀ i, X i → Y} (old : TableLimit l w f a)
    (hw : ∀ i x, 0 ≤ w i x) (hw1 : ∀ i, ∑ x, w i x = 1)
    (hf0 : ∀ i x, 0 ≤ f i x) (hf1 : ∀ i x, f i x ≤ 1)
    (V : ∀ i, X i → ℂ) (δ M o₁ o₂ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hM : 4/δ ≤ M)
    (h : ∀ᶠ i in l, CharacteristicQuantization.energy (w i) (V i) ≤ 1 ∧
      δ ≤ ‖finiteWeightedInner (w i) (residual (w i) (f i) (a i)) (V i)‖)
    (new : TableLimit l w f (fun i x =>
      (a i x,shiftedFiniteLabel M o₁ o₂ (δ/8) (by positivity) (V i x)))) :
    old.energy+δ^2/16 ≤ new.energy := by
  apply TableLimit.gain_of_eventual old new hw hf0 hf1
  filter_upwards [h] with i hi
  exact shifted_quantized_refine_gain (w i) (f i) (a i) (hw i) (hw1 i) (hf0 i) (hf1 i)
    (V i) δ M o₁ o₂ hδ hδ1 hM hi.1 hi.2

theorem exists_unit_interval_ultralimit {ι : Type*} (U : Ultrafilter ι) (g : ι → ℝ)
    (h : ∀ᶠ i in (U : Filter ι), g i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, Tendsto g (U : Filter ι) (𝓝 t) := by
  obtain ⟨t,ht,hlim⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).ultrafilter_le_nhds'
    (U.map g) (Ultrafilter.mem_map.mpr h)
  rw [Ultrafilter.coe_map] at hlim
  exact ⟨t,ht,hlim⟩

/-- Every fixed finite label set has compatible mass/moment ultralimits, without
any subsequence or assumption about the underlying spaces. -/
theorem TableLimit.nonempty_of_ultrafilter {ι Y : Type*} (U : Ultrafilter ι)
    {X : ι → Type*} [∀ i, Fintype (X i)]
    (w f : ∀ i, X i → ℝ) (a : ∀ i, X i → Y)
    (hw : ∀ i x, 0 ≤ w i x) (hw1 : ∀ i, ∑ x, w i x = 1)
    (hf0 : ∀ i x, 0 ≤ f i x) (hf1 : ∀ i x, f i x ≤ 1) :
    Nonempty (TableLimit (U : Filter ι) w f a) := by
  have hp (i : ι) (y : Y) : cellMass (w i) (a i) y ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact Finset.sum_nonneg fun x _ => by split <;> simp [hw]
    · rw [← hw1 i]
      apply Finset.sum_le_sum
      intro x _
      split <;> simp [hw]
  have hm (i : ι) (y : Y) : cellMoment (w i) (f i) (a i) y ∈ Set.Icc (0 : ℝ) 1 :=
    let H := cellMoment_mem (w i) (f i) (a i) (hw i) (hf0 i) (hf1 i) y
    ⟨H.1,H.2.trans (hp i y).2⟩
  have EP (y : Y) := exists_unit_interval_ultralimit U (fun i => cellMass (w i) (a i) y)
    (.of_forall fun i => hp i y)
  have EM (y : Y) := exists_unit_interval_ultralimit U (fun i => cellMoment (w i) (f i) (a i) y)
    (.of_forall fun i => hm i y)
  choose p hp₀ hp_lim using EP
  choose m hm₀ hm_lim using EM
  exact ⟨⟨p,m,hp_lim,hm_lim⟩⟩

#print axioms TableLimit.nonempty_of_ultrafilter
/-- Uniform inverse parameters give a single sequence of anchored low-degree
witnesses from a U-large set of middle-coordinate violations. -/
theorem exists_eventual_ternary_characteristic_witness (ε : ℝ) (hε : 0 < ε) :
    ∃ (D : ℕ) (δ : ℝ), 0 < δ ∧ δ ≤ 1 ∧
      ∀ {ι Y : Type} {l : Filter ι} (n : ι → ℕ)
        (f : ∀ i, TWord (n i) → ℝ) (a : ∀ i, TWord (n i) → Y)
        (_hf0 : ∀ i x, 0 ≤ f i x) (_hf1 : ∀ i x, f i x ≤ 1),
        (∀ᶠ i in l, ∃ (g h : TWord (n i) → ℂ),
          (∀ x, ‖g x‖ ≤ 1) ∧ (∀ x, ‖h x‖ ≤ 1) ∧
          ε ≤ ‖tensorCorr ternaryBaseMass g (residual (tensorWordMass ternaryNoiseWeight) (f i) (a i)) h‖) →
        ∃ (P : ∀ i, UnitPhaseWord (Fin (n i)) (Fin 3)) (L : ∀ i, TWord (n i) → ℂ),
          (∀ᶠ i in l, (∀ j, (P i).val j 0 = 1) ∧
            (∀ k, D < ternaryWordDegree k → complexTernaryCoeff (L i) k = 0) ∧
            CharacteristicQuantization.energy (tensorWordMass ternaryNoiseWeight)
              (fun x => L i x * wordProductTest (P i).val x) ≤ 1 ∧
            δ ≤ ‖finiteWeightedInner (tensorWordMass ternaryNoiseWeight)
              (residual (tensorWordMass ternaryNoiseWeight) (f i) (a i))
              (fun x => L i x * wordProductTest (P i).val x)‖) := by
  obtain ⟨D,δ₀,hδ₀,H⟩ := ternary_global_inverse_product_correlation ε hε
  let δ := min δ₀ 1
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  refine ⟨D,δ,hδ,min_le_right _ _,?_⟩
  intro ι Y l n f a hf0 hf1 bad
  let W (i : ι) := UnitPhaseWord (Fin (n i)) (Fin 3) × (TWord (n i) → ℂ)
  let Good (i : ι) (p : W i) :=
    (∀ j, p.1.val j 0 = 1) ∧
    (∀ k, D < ternaryWordDegree k → complexTernaryCoeff p.2 k = 0) ∧
    CharacteristicQuantization.energy (tensorWordMass ternaryNoiseWeight)
      (fun x => p.2 x * wordProductTest p.1.val x) ≤ 1 ∧
    δ ≤ ‖finiteWeightedInner (tensorWordMass ternaryNoiseWeight)
      (residual (tensorWordMass ternaryNoiseWeight) (f i) (a i))
      (fun x => p.2 x * wordProductTest p.1.val x)‖
  have hev : ∀ᶠ i in l, ∃ p : W i, Good i p := by
    filter_upwards [bad] with i hi
    obtain ⟨g,h,hg,hh,hfail⟩ := hi
    let w := tensorWordMass (n := n i) ternaryNoiseWeight
    obtain ⟨hw,_⟩ := ternaryWordMass_mem (n i)
    obtain ⟨P,L,hP,hL,hLE,hcor⟩ := H (n i) (residual w (f i) (a i)) g h
      (residual_unit_bound w (f i) (a i) hw (hf0 i) (hf1 i)) hg hh hfail
    refine ⟨(P,L),hP,hL,?_,(min_le_left _ _).trans hcor⟩
    have hphase (x : TWord (n i)) : ‖wordProductTest P.val x‖ = 1 := by
      simp [wordProductTest,norm_prod,P.property]
    simpa [CharacteristicQuantization.energy,Complex.norm_mul,hphase] using hLE
  let p (i : ι) : W i := if hi : ∃ p : W i, Good i p then Classical.choose hi
    else (⟨fun _ _ => 1,fun _ _ => norm_one⟩,fun _ => 0)
  have hp : ∀ᶠ i in l, Good i (p i) := by
    filter_upwards [hev] with i hi
    dsimp [p]
    rw [dite_eq_left hi]
    exact Classical.choose_spec hi
  exact ⟨fun i => (p i).1,fun i => (p i).2,hp⟩

#print axioms exists_eventual_ternary_characteristic_witness
#print axioms TableLimit.shifted_gain
end Green17.CharacteristicRefinement
