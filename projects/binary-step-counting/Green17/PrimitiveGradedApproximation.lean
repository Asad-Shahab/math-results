module
public import Green17.PrimitiveGradeZero
public import Green17.PrimitiveCatalogue
public import Green17.AmbientWickCompletion

public section
open Filter MeasureTheory WithLp ProbabilityTheory
open scoped Topology BigOperators
namespace Green17.SymmetricChaos
open HermiteProduct

variable (U : Ultrafilter ℕ) (ιn : ℕ → Type*) [∀ i, Fintype (ιn i)] [∀ i, DecidableEq (ιn i)]

abbrev PrimitiveApproximable (X : ∀ i, (ιn i → ℝ) →₂[std (ιn i)] ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ F : PrimitiveFiniteForm U ιn,
    ∀ᶠ i in (U : Filter ℕ), dist (F.physical U ιn i) (X i) ≤ ε

theorem PrimitiveApproximable.add {X Y : ∀ i, (ιn i → ℝ) →₂[std (ιn i)] ℝ}
    (hX : PrimitiveApproximable U ιn X) (hY : PrimitiveApproximable U ιn Y) :
    PrimitiveApproximable U ιn (fun i => X i + Y i) := by
  intro ε hε
  obtain ⟨F,hF⟩ := hX (ε/2) (half_pos hε)
  obtain ⟨G,hG⟩ := hY (ε/2) (half_pos hε)
  refine ⟨F.add U ιn G,?_⟩
  filter_upwards [hF,hG] with i hi hj
  rw [PrimitiveFiniteForm.add_physical]
  have hh := (dist_add_add_le (F.physical U ιn i) (G.physical U ιn i) (X i) (Y i))
  exact hh.trans (by linarith)

theorem PrimitiveApproximable.finsetSum {K : Type*} (s : Finset K)
    (X : K → ∀ i, (ιn i → ℝ) →₂[std (ιn i)] ℝ)
    (hX : ∀ k ∈ s, PrimitiveApproximable U ιn (X k)) :
    PrimitiveApproximable U ιn (fun i => ∑ k ∈ s, X k i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro ε he
    exact ⟨PrimitiveFiniteForm.zero U ιn,Eventually.of_forall fun i => by
      simp only [Finset.sum_empty,PrimitiveFiniteForm.zero_physical,dist_self]
      exact he.le⟩
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact PrimitiveApproximable.add U ιn (hX k (Finset.mem_insert_self _ _))
      (ih (fun j hj => hX j (Finset.mem_insert_of_mem hj)))

theorem primitiveApproximable_of_uniformlyGraded (hU : (U : Filter ℕ) ≤ atTop)
    (X : ∀ i, (ιn i → ℝ) →₂[std (ιn i)] ℝ)
    (hX : UniformlyGraded ιn X) (R : ℝ) (hR : ∀ i, ‖X i‖ ≤ R) :
    PrimitiveApproximable U ιn X := by
  obtain ⟨D,A,hS,ha⟩ := hX
  have he (i : ℕ) : X i = ∑ k : Fin D, chaosL2 (A i k) := (ha i).symm
  rw [funext he]
  apply PrimitiveApproximable.finsetSum U ιn Finset.univ
  intro k _
  let B : GradeFamilies ιn k.val := ⟨fun i => ⟨toLp 2 (A i k),hS i k⟩,
    ⟨R,fun i => by
      change ‖toLp 2 (A i k)‖ ≤ R
      rw [← wordNorm_eq_toLp_norm]
      exact (wordNorm_le_norm_chaosL2 (hS i k)).trans
        ((norm_graded_term_le (A i) k).trans (by rw [ha i]; exact hR i))⟩⟩
  intro ε hε
  by_cases hk : k.val = 0
  ·
    let hB : GradeFamilies ιn 0 := hk ▸ B
    obtain ⟨F,hF⟩ := exists_primitiveForm_approx_gradeZero U ιn hB ε hε
    refine ⟨F,?_⟩
    filter_upwards [hF] with i hi
    have heq (d : ℕ) (h : d = 0) (C : GradeFamilies ιn d) :
        gradeChaos ιn 0 i ((h ▸ C : GradeFamilies ιn 0).val i) =
          gradeChaos ιn d i (C.val i) := by subst d; rfl
    change dist (F.physical U ιn i) (gradeChaos ιn 0 i ((hk ▸ B : GradeFamilies ιn 0).val i)) ≤ ε at hi
    rw [heq _ hk B] at hi
    exact hi
  ·
    exact exists_primitiveForm_approx_grade U ιn hU k.val (by omega) B ε hε

/-- Any uniformly L²-bounded bounded-degree chaos family has a phase
limit given by an actual function of one countable Gaussian primitive model. -/
theorem bounded_graded_family_phase_model (hU : (U : Filter ℕ) ≤ atTop)
    (X : ∀ i, (ιn i → ℝ) →₂[std (ιn i)] ℝ)
    (hX : UniformlyGraded ιn X) (R : ℝ) (hR : ∀ i, ‖X i‖ ≤ R) :
    ∃ (D : ℕ → ℕ) (B : ∀ j, GradeFamilies ιn (D j))
      (ν : ProbabilityMeasure (ℕ → ℝ)) (V : (ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ),
      AmbientMarginals ιn U D B ν ∧
      ∀ t : ℝ, Tendsto (fun i => ∫ x, smoothPhase t (X i x) ∂std (ιn i))
        (U : Filter ℕ) (𝓝 (∫ x, smoothPhase t (V x) ∂(ν : Measure (ℕ → ℝ)))) := by
  let ε (n : ℕ) := (1:ℝ) / (n+1)
  have hpos (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hz : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hA := primitiveApproximable_of_uniformlyGraded U ιn hU X hX R hR
  choose F hF using fun n => hA (ε n) (hpos n)
  obtain ⟨D,B,E,hD,hB,hE⟩ := exists_primitiveCatalogue U ιn F
  obtain ⟨ν,_,hν⟩ := exists_countable_primitive_model ιn U D hD B hB
  have hclose (n : ℕ) : ∀ᶠ i in (U : Filter ℕ), dist ((E n).physical ιn D B i) (X i) ≤ ε n := by
    simpa only [hE] using hF n
  obtain ⟨V,hV⟩ := ambient_wick_completion ιn U D hD B hB ν hν X E ε hz hclose
  exact ⟨D,B,ν,V,hν,hV⟩

#print axioms bounded_graded_family_phase_model
end Green17.SymmetricChaos
