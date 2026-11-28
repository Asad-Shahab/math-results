module
public import Green17.TerminalJointObservations

public section
open MeasureTheory ProbabilityTheory Filter Set WithLp
open scoped ENNReal
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.PrefixHitting Green17.GaussianPrefix

variable {K : Type} [Encodable K]
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ)
variable (D : K → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
variable (R : RoleProjectionData S U D A (originalWindowGenerators S U D A) originalWindowSizes)
local notation "V" => originalWindowGenerators S U D A
local notation "W" => originalWindowSizes

variable {G B L : Type*} [AddCommGroup G] [Countable G] [AddCommGroup B]
variable (F : G →+ (L → B)) (P : Set (Fin 3 → L))

/-- The exact finite counting law hits every positive-measure set of the
concrete terminal observations in all three roles. -/
theorem productTerminal_finite_sameSet (C : GaussianHeadCoefficients S U D A V W R)
    (X : Fin 3 → (ℕ → ℝ) → GaussianTerm S U D A R C) (hXm : ∀ j, Measurable (X j))
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : RoleProjectedMarginals S U D A V W R ν)
    (hX : ∀ j, (Subtype.val ∘ X j) =ᵐ[(ν : Measure (ℕ → ℝ))] gaussianHeadPath S U D A V W R j)
    (hU : (U : Filter ℕ) ≤ atTop) (hF : Function.Injective F) (hP : ∀ s, (fun _ => s) ∈ P)
    (n : ℕ) (E : Set (ProductTerminalHead S U D A R (G := G) n)) (hE : MeasurableSet E)
    (hpos : 0 < (productTerminalMarginalLaw S U D A R (G := G) C ((ν : Measure (ℕ → ℝ)).map (X 0)))
      (productTerminalHead S U D A R C n ⁻¹' E)) :
    0 < (productTerminalJointLaw F P ν) {x | ∀ j,
      productTerminalJointHead S U D A R F P C X n x j ∈ E} := by
  classical
  obtain ⟨e,he⟩ := exists_projectedHead_finiteEquiv S U hU D A V W R n n (originalWindowSizes_cutoff n)
  let J := RoleProjectedBoundedHead S U D A V W R n n
  letI : Fintype J := inferInstance
  letI : DecidableEq J := Classical.decEq _
  let b (x : EuclideanSpace ℝ J) (i : RoleProjectedHead S U D A V W R n) := x (e.symm i)
  have hb : Measurable b := Measurable.of_eval fun i => (PiLp.continuous_apply 2 _ _).measurable
  let resize : ((PhaseMargin (G := G) × EuclideanSpace ℝ J) × (Fin n → Fin 3)) →
      ProductTerminalHead S U D A R (G := G) n :=
    Prod.map (Prod.map id b) id
  have hresize : Measurable resize := (measurable_id.prodMap hb).prodMap measurable_id
  let E' := resize ⁻¹' E
  have hE' : MeasurableSet E' := hresize hE
  let β := Measure.pi (fun _ : Fin n => rawSingleMarginal)
  let γ := (ν : Measure (ℕ → ℝ)).map (X 0)
  have hγ : IsProbabilityMeasure γ :=
    (Measure.isProbabilityMeasure_map_iff (hXm 0).aemeasurable).mpr inferInstance
  let roleG (j : Fin 3) (x : ℕ → ℝ) : EuclideanSpace ℝ J :=
    toLp 2 (fun i => x (ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A V W R n (e i)) j))
  have hroleG (j : Fin 3) : Measurable (roleG j) :=
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_apply _)).measurable
  have hroleG_std (j : Fin 3) : (ν : Measure (ℕ → ℝ)).map (roleG j) = stdGaussian (EuclideanSpace ℝ J) :=
    RoleProjectedCatalogue_finiteHead_roleLaw S U hU D A V W R ν hν n e.toEmbedding j
  let AHead := compatibleHead (gaussianHeadTransition S U D A V W R C) n
  have hAHead : Measurable AHead := measurable_compatibleHead _ _
  have hHead (j : Fin 3) : AHead ∘ X j =ᵐ[(ν : Measure (ℕ → ℝ))] b ∘ roleG j := by
    filter_upwards [hX j] with x hx
    funext i
    change (X j x).val = _ at hx
    change (X j x).val n i = _
    rw [hx]
    simp [gaussianHeadPath,b,roleG]
  have hγmap : γ.map AHead = (stdGaussian (EuclideanSpace ℝ J)).map b := by
    rw [show γ = (ν : Measure (ℕ → ℝ)).map (X 0) from rfl,Measure.map_map hAHead (hXm 0),
      Measure.map_congr (hHead 0),← Measure.map_map hb (hroleG 0),hroleG_std 0]
  have hmarg : (productTerminalMarginalLaw S U D A R (G := G) C γ).map
        (productTerminalHead S U D A R C n) =
      (((phaseHaar (⊥ : AddSubgroup G)).prod (stdGaussian (EuclideanSpace ℝ J))).prod β).map resize := by
    unfold productTerminalMarginalLaw productTerminalHead resize
    rw [← Measure.map_prod_map _ _ (measurable_id.prodMap hAHead) (measurable_rawPrefix n),
      ← Measure.map_prod_map _ _ (measurable_id.prodMap hb) measurable_id,
      ← Measure.map_prod_map _ _ measurable_id hAHead,
      ← Measure.map_prod_map _ _ measurable_id hb, hγmap,
      show rawMarginalWordLaw.map (rawPrefix n) = β from infiniteRawPrefix_map _ n]
    simp only [Measure.map_id]
  have hp' : 0 < (((phaseHaar (⊥ : AddSubgroup G)).prod (stdGaussian (EuclideanSpace ℝ J))).prod β) E' := by
    rw [← Measure.map_apply hresize hE,← hmarg,Measure.map_apply (measurable_productTerminalHead S U D A R C n) hE]
    exact hpos
  have hfin := RoleProjectedCatalogue_phaseRaw_sameSet S U D A V W R ν hν n n n e.toEmbedding he F hF P hP β E' hE' hp'
  let FF := projectedFiniteHead S U D A V W R n e.toEmbedding
  have hFF : Measurable FF :=
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_apply _)).measurable
  let gg := (allGaussianRoles (ι := J)) ∘ FF
  have hgg : Measurable gg := continuous_allGaussianRoles.measurable.comp hFF
  let M := Prod.map (Prod.map (allPhaseRoles F P) gg) (rawPrefix (B := ternaryPhaseSupport) n)
  have hM : Measurable M := ((continuous_allPhaseRoles F P).measurable.prodMap hgg).prodMap (measurable_rawPrefix n)
  let E'' := {q : ((PhaseMargin (G := G) × PhaseMargin (G := G) × PhaseMargin (G := G)) ×
      (EuclideanSpace ℝ J × EuclideanSpace ℝ J × EuclideanSpace ℝ J)) × (Fin n → ternaryPhaseSupport) |
    ((q.1.1.1,q.1.2.1), fun i => (q.2 i).val 0) ∈ E' ∧
    ((q.1.1.2.1,q.1.2.2.1), fun i => (q.2 i).val 1) ∈ E' ∧
    ((q.1.1.2.2,q.1.2.2.2), fun i => (q.2 i).val 2) ∈ E'}
  have hmE : MeasurableSet E'' := by
    apply MeasurableSet.inter _ (MeasurableSet.inter _ _)
    all_goals
      apply hE'.preimage
      refine (by fun_prop : Measurable _).prodMk ?_
      exact Measurable.of_eval fun i => (measurable_rawRole _).comp ((measurable_pi_apply i).comp measurable_snd)
  have hmap : (productTerminalJointLaw F P ν).map M =
      ((((phaseHaar (phaseResonance F P)).map (allPhaseRoles F P)).prod
      (((ν : Measure (ℕ → ℝ)).map FF).map allGaussianRoles)).prod
        (Measure.pi (fun _ : Fin n => (ternaryPhaseProbability : Measure ternaryPhaseSupport)))) := by
    unfold productTerminalJointLaw M
    rw [← Measure.map_prod_map _ _ ((continuous_allPhaseRoles F P).measurable.prodMap hgg) (measurable_rawPrefix n),
      ← Measure.map_prod_map _ _ (continuous_allPhaseRoles F P).measurable hgg,
      ← Measure.map_map continuous_allGaussianRoles.measurable hFF,
      show rawJointWordLaw.map (rawPrefix n) = _ from infiniteRawPrefix_map _ n]
  have hposJ : 0 < (productTerminalJointLaw F P ν) (M ⁻¹' E'') := by
    rw [← Measure.map_apply hM hmE,hmap]
    exact hfin
  have hfull (j : Fin 3) : ∀ᵐ x ∂(productTerminalJointLaw F P ν),
      AHead (X j x.1.2) = b (roleG j x.1.2) := by
    have hp : MeasurePreserving (fun x : ProductTerminalJoint F P => x.1.2)
        (productTerminalJointLaw F P ν) (ν : Measure (ℕ → ℝ)) :=
      MeasurePreserving.comp measurePreserving_snd measurePreserving_fst
    have h : ∀ᵐ y ∂(productTerminalJointLaw F P ν).map (fun x : ProductTerminalJoint F P => x.1.2),
        AHead (X j y) = b (roleG j y) := by
      rw [hp.map_eq]
      exact hHead j
    exact ae_of_ae_map hp.measurable.aemeasurable h
  have hs : (M ⁻¹' E'') =ᵐ[productTerminalJointLaw F P ν]
      {x | ∀ j, productTerminalJointHead S U D A R F P C X n x j ∈ E} := by
    filter_upwards [hfull 0,hfull 1,hfull 2] with x h0 h1 h2
    change (x ∈ M ⁻¹' E'') = _
    have h0' : resize (((allPhaseRoles F P x.1.1).1,(gg x.1.2).1), fun i => (x.2 i.val).val 0) =
        productTerminalJointHead S U D A R F P C X n x 0 := by
      change ((phaseRole F P 0 x.1.1,b (roleG 0 x.1.2)),_) = ((phaseRole F P 0 x.1.1,AHead (X 0 x.1.2)),_)
      rw [h0] <;> rfl
    have h1' : resize (((allPhaseRoles F P x.1.1).2.1,(gg x.1.2).2.1), fun i => (x.2 i.val).val 1) =
        productTerminalJointHead S U D A R F P C X n x 1 := by
      change ((phaseRole F P 1 x.1.1,b (roleG 1 x.1.2)),_) = ((phaseRole F P 1 x.1.1,AHead (X 1 x.1.2)),_)
      rw [h1] <;> rfl
    have h2' : resize (((allPhaseRoles F P x.1.1).2.2,(gg x.1.2).2.2), fun i => (x.2 i.val).val 2) =
        productTerminalJointHead S U D A R F P C X n x 2 := by
      change ((phaseRole F P 2 x.1.1,b (roleG 2 x.1.2)),_) = ((phaseRole F P 2 x.1.1,AHead (X 2 x.1.2)),_)
      rw [h2] <;> rfl
    apply propext
    change
      (resize (((allPhaseRoles F P x.1.1).1,(gg x.1.2).1), fun i => (x.2 i.val).val 0) ∈ E ∧
       resize (((allPhaseRoles F P x.1.1).2.1,(gg x.1.2).2.1), fun i => (x.2 i.val).val 1) ∈ E ∧
       resize (((allPhaseRoles F P x.1.1).2.2,(gg x.1.2).2.2), fun i => (x.2 i.val).val 2) ∈ E) ↔ _
    rw [h0',h1',h2']
    refine ⟨?_,fun h => ⟨h 0,h 1,h 2⟩⟩
    intro h j
    fin_cases j
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  rwa [← measure_congr hs]

#print axioms productTerminal_finite_sameSet
end Green17.PhaseHaar
