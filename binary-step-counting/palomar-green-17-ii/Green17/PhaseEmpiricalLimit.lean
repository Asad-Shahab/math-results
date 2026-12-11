module
public import Green17.PhaseTripleLaw
public import Green17.PhaseHaarLimit
public import Green17.LocalDeficit
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! For nonzero complementary phase arrays, the actual finite-product phase
laws converge to the Haar law of the exact joint resonance group. -/
public section
open MeasureTheory Filter Set
open scoped BigOperators Topology
namespace Green17.PhaseHaar

variable {G S : Type*} [AddCommGroup G] [Countable G] {N : ℕ → ℕ}
variable (F : G →+ (S → ScalarPhaseArray N)) (D : Set (Fin 3 → S))

@[expose] def atomArray (a : Fin 3 → G) (d : D) : ScalarPhaseArray N :=
  ∑ j, F (a j) (d.val j)

@[expose] def wordPhase (n : ℕ) (x : Fin (N n) → D) :
    phaseDual (phaseResonance F D) :=
  ⟨fun a => ∑ i, atomArray F D a (x i) n i, ⟨by
    intro a b
    simp [atomArray,Finset.sum_add_distrib],
    by
      intro a ha
      have hz : ∀ d : D, atomArray F D a d = 0 := by
        intro d
        exact congrFun (show (fun d : D => atomArray F D a d) = 0 from ha) d
      simp [hz]⟩⟩

omit [Countable G] in
theorem wordPhase_character (n : ℕ) (x : Fin (N n) → D) (a : Fin 3 → G) :
    (AddCircle.toCircle ((wordPhase F D n x).val a) : ℂ) =
      ∏ i, (AddCircle.toCircle (atomArray F D a (x i) n i) : ℂ) := by
  have h (t : Finset (Fin (N n))) :
      (AddCircle.toCircle (∑ i ∈ t, atomArray F D a (x i) n i) : ℂ) =
        ∏ i ∈ t, (AddCircle.toCircle (atomArray F D a (x i) n i) : ℂ) := by
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t hit ih => simp [Finset.sum_insert hit,Finset.prod_insert hit,AddCircle.toCircle_add,ih]
  exact h Finset.univ

section FiniteLaws
variable [Fintype D] [MeasurableSpace D] [MeasurableSingletonClass D]
variable (μ : Measure D) [IsProbabilityMeasure μ]

@[expose] noncomputable def empiricalPhase (n : ℕ) : ProbabilityMeasure (phaseDual (phaseResonance F D)) :=
  ⟨(Measure.pi fun _ : Fin (N n) => μ).map (wordPhase F D n),
    (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr inferInstance⟩

omit [Countable G] in
theorem empiricalPhase_character (n : ℕ) (a : Fin 3 → G) :
    (∫ p, (AddCircle.toCircle (p.val a) : ℂ) ∂(empiricalPhase F D μ n).val) =
      ∏ i, ∑ d : D, (μ.real {d} : ℂ) * (AddCircle.toCircle (atomArray F D a d n i) : ℂ) := by
  have h : Measurable (fun p : phaseDual (phaseResonance F D) =>
      (AddCircle.toCircle (p.val a) : ℂ)) :=
    (continuous_subtype_val.comp (continuous_evalPhase (phaseResonance F D) a)).measurable
  change (∫ p, (AddCircle.toCircle (p.val a) : ℂ) ∂((Measure.pi _).map (wordPhase F D n))) = _
  rw [integral_map (measurable_of_finite _).aemeasurable h.aestronglyMeasurable]
  simp only [wordPhase_character]
  let g (i : Fin (N n)) (d : D) : ℂ := AddCircle.toCircle (atomArray F D a d n i)
  change (∫ x : Fin (N n) → D, ∏ i, g i (x i) ∂(Measure.pi fun _ => μ)) = _
  rw [integral_fintype_prod_eq_prod g]
  apply Finset.prod_congr rfl
  intro i _
  rw [integral_fintype]
  · simp [g,Complex.real_smul]
  · exact (integrable_const (1 : ℝ)).mono' (measurable_of_finite _).aestronglyMeasurable
      (Eventually.of_forall fun _ => by simp [g])

theorem empiricalPhase_tendsto_haar (U : Ultrafilter ℕ)
    (K : AddSubgroup (ScalarPhaseArray N))
    (hK : ∀ a ∈ K, a ∈ boundedPhaseSubgroup N U → a = 0)
    (hF : ∀ g s, F g s ∈ K)
    (o : D) (ho : ∀ g j, F g (o.val j) = 0)
    (hμ : ∀ d : D, 0 < μ.real {d}) :
    Tendsto (empiricalPhase F D μ) (U : Filter ℕ) (𝓝 (phaseProbability (phaseResonance F D))) := by
  classical
  apply tendsto_phaseHaar_of_resonance_moments
  intro a
  simp only [empiricalPhase_character]
  by_cases ha : a ∈ phaseResonance F D
  · simp only [ite_eq_left ha]
    have hz (d : D) : atomArray F D a d = 0 :=
      congrFun (show (fun d : D => atomArray F D a d) = 0 from ha) d
    have hsum : (∑ d : D, (μ.real {d} : ℂ)) = 1 := by
      rw [← Complex.ofReal_sum]
      simp
    simp [hz,hsum]
  · simp only [ite_eq_right ha]
    have hsome : ∃ d : D, atomArray F D a d ≠ 0 := by
      by_contra! hh
      apply ha
      exact funext hh
    obtain ⟨d,hd⟩ := hsome
    have hout : atomArray F D a d ∉ boundedPhaseSubgroup N U := fun h =>
      hd (hK _ (K.sum_mem fun j _ => hF (a j) (d.val j)) h)
    have hzero : atomArray F D a o = 0 := by simp [atomArray,ho]
    apply anchored_phase_product_vanishes Finset.univ (fun d => μ.real {d})
      (fun _ _ => measureReal_nonneg) (by simp) U (atomArray F D a)
      (Finset.mem_univ o) (Finset.mem_univ d) (hμ o) (hμ d) hzero hout

end FiniteLaws
#print axioms empiricalPhase_tendsto_haar
end Green17.PhaseHaar
