module
public import Green17.CascadePhaseObservation

public section
open Filter MeasureTheory
open scoped Topology BigOperators
namespace Green17.PhaseHaar
open Green17 CharacteristicRefinement

variable (N : ℕ → ℕ) (U : Ultrafilter ℕ)
variable (mark : ∀ i, TWord (N i) → Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
variable (base : CharacteristicLevel N)
local notation "J" => CascadeWitnessIndex U N mark ε hε base
local notation "K" => PhaseObservationIndex J × Fin 3
local notation "A" => cascadePhaseArray N U mark ε hε base
variable (r : ScalarPhaseArray N →+ boundedPhaseSubgroup N (U : Filter ℕ))
local notation "F" => complementPhaseInclusion U A r
local notation "P" => ternaryPhaseSupport
local notation "Φ" => CascadeCompPhase N U mark ε hε base r
local notation "V" => cascadeObservation N U mark ε hε base r
local notation "E" => cascadeJointEmpirical N U mark ε hε base r

@[expose] def cascadeForgetMarks : ((Φ × (Fin 3 → Bool)) × (K → ℂ)) → Φ × (K → ℂ) :=
  fun x => (x.1.1,x.2)

theorem continuous_cascadeForgetMarks : Continuous (cascadeForgetMarks N U mark ε hε base r) := by
  exact (continuous_fst.comp continuous_fst).prodMk continuous_snd

set_option maxHeartbeats 3000000 in
/-- After forgetting the marks, the actual cascade weak law has exactly
independent Haar phase. Includes all raw bounded phases and their projections. -/
theorem cascadeJointLimit_haar
    (hr : r.comp (boundedPhaseSubgroup N (U : Filter ℕ)).subtype =
      AddMonoidHom.id (boundedPhaseSubgroup N (U : Filter ℕ)))
    (ν : ProbabilityMeasure ((Φ × (Fin 3 → Bool)) × (K → ℂ)))
    (hν : Tendsto E (U : Filter ℕ) (𝓝 ν)) :
    let ξ := ν.map (cascadeForgetMarks N U mark ε hε base r)
    (ξ : Measure (Φ × (K → ℂ))) = (phaseHaar (phaseResonance F P)).prod
      ((ξ : Measure (Φ × (K → ℂ))).map Prod.snd) := by
  classical
  let μ : Measure P := ternaryPhaseProbability
  have : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (ternaryPhaseProbability : Measure P))
  let q := cascadeForgetMarks N U mark ε hε base r
  let ξ := ν.map q
  change ξ.val = _
  let y (n : ℕ) (x : Fin (N n) → P) (t : K) := V t.1 n (fun i => (x i).val t.2)
  have hq : Continuous q := continuous_cascadeForgetMarks N U mark ε hε base r
  have hξ : Tendsto (countablePhaseFeatures F P μ y) (U : Filter ℕ) (𝓝 ξ) := by
    apply (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ ν hν hq).congr'
    apply Filter.Eventually.of_forall
    intro n
    apply Subtype.ext
    change ((Measure.pi fun _ : Fin (N n) => μ).map
      (cascadeJointObservation N U mark ε hε base r n)).map q = _
    rw [Measure.map_map hq.measurable (measurable_of_finite _)]
    rfl
  have hFin (s : Finset K) : Tendsto
      (empiricalPhaseFeatures F P μ (fun n x => finiteObservation s (y n x)))
      (U : Filter ℕ) (𝓝 (ξ.map (Prod.map id (finiteObservation s)))) := by
    apply (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ ξ hξ
      (continuous_id.prodMap (continuous_finiteObservation s))).congr'
    exact .of_forall fun n => countablePhaseFeatures_map_finite F P μ y s n
  have hA (j : J) : A j 0 = 0 := phaseWitnessArray_anchor _ j
  obtain ⟨hL,hF,_⟩ := complementPhase_hypotheses U A r hr
  let o : P := ⟨fun _ => 0,by simp [ternaryPhaseSupport,ternaryAtomSupport]⟩
  have ho (g) (j : Fin 3) : F g (o.val j) = 0 :=
    complementPhaseInclusion_anchor U A r hA g
  apply countablePhaseFeatures_limit_independent F P μ U r.ker hL hF o ho
    ternaryPhaseProbability_full_support y ξ hFin (fun _ => SpectralIndex N)
  intro s η hη
  let f (n : ℕ) (j : s) := V j.val.1 n
  let index (j : s) := cascadeObservationDegree N U mark ε hε base j.val.1
  let Deg := s.attach.sup index
  have hDeg (j : s) : index j ≤ Deg := Finset.le_sup (s := s.attach) (f := index) (Finset.mem_attach _ _)
  have hB : ∀ᶠ n in (U : Filter ℕ), (∑ j : s, ∑ x,
      tensorWordMass ternaryNoiseWeight x * ‖f n j x‖^2) ≤ Fintype.card s := by
    apply Filter.Eventually.of_forall
    intro n
    calc
      _ ≤ ∑ _j : s, (1 : ℝ) := Finset.sum_le_sum (fun j _ =>
        show CharacteristicQuantization.energy (tensorWordMass ternaryNoiseWeight) (V j.val.1 n) ≤ 1
          from cascadeObservation_energy N U mark ε hε base r j.val.1 n)
      _ = _ := by simp
  have hBound (j : J) := boundedPhaseFamily_eventually_energy U A r j
  choose C hC hE using hBound
  let radius (i : PhaseObservationIndex J) := match i with | .inl (.inr j) => C j | _ => 0
  let total : ℝ := ∑ j : s, radius j.val.1
  have hrad (i : PhaseObservationIndex J) : 0 ≤ radius i := by
    rcases i with (j | j) | ⟨j,d⟩
    · exact le_rfl
    · exact hC j
    · exact le_rfl
  have hOne (j : s) : ∀ᶠ n in (U : Filter ℕ),
      (∀ k, Deg < ternaryWordDegree k → complexTernaryCoeff (f n j) k = 0) ∨
      ∃ (C' : Fin (N n) → Fin 3 → AddCircle (1 : ℝ)) (a : Fin 3),
        (∀ i, C' i a = 0) ∧
        (∑ i, ∑ x, ternaryNoiseWeight x * ‖C' i x‖^2) ≤ total ∧
        f n j = fun x => ∏ i, (AddCircle.toCircle (C' i (x i)) : ℂ) := by
    have hle := hDeg j
    have hsum : radius j.val.1 ≤ total := Finset.single_le_sum
      (fun (k : s) _ => hrad k.val.1) (Finset.mem_univ j)
    rcases hj : j.val.1 with (a | a) | ⟨a,d⟩
    · exact .of_forall fun n => Or.inl fun k hk => by
        simpa only [f,hj,cascadeObservation] using cascadePolynomial_high_zero N U mark ε hε base a n k
          (by have H := hle.trans_lt hk; simpa [index,hj,cascadeObservationDegree] using H)
    · filter_upwards [hE a] with n hn
      right
      refine ⟨fun i a' => boundedPhaseFamily U A r a a' n i,0,?_,?_,?_⟩
      · intro i
        exact congrFun (congrFun (boundedWitnessPhase_anchor U A r hA a) n) i
      · exact hn.trans (by simpa only [hj,radius] using hsum)
      · simp only [f,hj,cascadeObservation]
        rfl
    · exact .of_forall fun n => Or.inl fun k hk => by
        simpa only [f,hj,cascadeObservation] using ternaryDegreeProject_high_zero d
          (boundedWitnessPhase U A r a n) k
          (by have H := hle.trans_lt hk; simpa [index,hj,cascadeObservationDegree] using H)
  exact mixed_phase_and_low_features_have_modes μ U N (fun j x => x.val j.val.2)
    (fun j => ternaryPhaseProbability_uniform_role j.val.2) f Deg (Fintype.card s) total hB
      (Filter.eventually_all.mpr hOne) η hη

#print axioms cascadeJointLimit_haar
end Green17.PhaseHaar
