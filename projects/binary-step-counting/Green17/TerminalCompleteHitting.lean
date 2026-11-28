module
public import Green17.TerminalFiniteHitting

public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.PrefixHitting

private theorem indepFun_push_preserving {Ω M H T : Type*}
    [MeasurableSpace Ω] [MeasurableSpace M] [MeasurableSpace H] [MeasurableSpace T]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (μ : Measure M) [IsProbabilityMeasure μ]
    (f : Ω → M) (hf : MeasurePreserving f ν μ) (p : M → H) (t : M → T)
    (hp : Measurable p) (ht : Measurable t) (h : IndepFun (p ∘ f) (t ∘ f) ν) :
    IndepFun p t μ := by
  apply (indepFun_iff_map_prod_eq_prod_map_map hp.aemeasurable ht.aemeasurable).2
  have H := h.map_prod_eq_prod_map_map
    (hp.comp hf.measurable).aemeasurable (ht.comp hf.measurable).aemeasurable
  rw [show (fun x => ((p ∘ f) x,(t ∘ f) x)) = (fun x => (p x,t x)) ∘ f from rfl,
    ← Measure.map_map (hp.prodMk ht) hf.measurable, ← Measure.map_map hp hf.measurable,
    ← Measure.map_map ht hf.measurable, hf.map_eq] at H
  exact H

variable {K : Type} [Encodable K]
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ)
variable (D : K → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
variable (R : RoleProjectionData S U D A (originalWindowGenerators S U D A) originalWindowSizes)
local notation "V" => originalWindowGenerators S U D A
local notation "W" => originalWindowSizes

variable {G B L : Type*} [AddCommGroup G] [Countable G] [AddCommGroup B]
variable (F : G →+ (L → B)) (P : Set (Fin 3 → L))

abbrev ProductTerminalObservation := (PhaseMargin (G := G) × (K → ℝ)) × (ℕ → Fin 3)

@[expose] noncomputable def productTerminalObserve (C : GaussianHeadCoefficients S U D A V W R)
    (hD : ∀ k, 0 < D k) :
    ProductTerminalMargin S U D A R (G := G) C → ProductTerminalObservation (G := G) (K := K) :=
  Prod.map (Prod.map id (gaussianTerminalOriginal S U D A R C hD)) id

theorem measurable_productTerminalObserve (C : GaussianHeadCoefficients S U D A V W R)
    (hD : ∀ k, 0 < D k) : Measurable (productTerminalObserve S U D A R (G := G) C hD) :=
  (measurable_id.prodMap (measurable_gaussianTerminalOriginal S U D A R C hD)).prodMap measurable_id

@[expose] noncomputable def productTerminalObserveSplit (hD : ∀ k, 0 < D k) (n : ℕ)
    (z : ProductTerminalHead S U D A R (G := G) n × ProductTerminalTail (K := K) n) :
    ProductTerminalObservation (G := G) (K := K) :=
  ((z.1.1.1,gaussianObserveSplit S U D A R hD n (z.1.1.2,z.2.1)),rawJoin n (z.1.2,z.2.2))

theorem measurable_productTerminalObserveSplit (hD : ∀ k, 0 < D k) (n : ℕ) :
    Measurable (productTerminalObserveSplit S U D A R (G := G) hD n) := by
  let T := ProductTerminalHead S U D A R (G := G) n × ProductTerminalTail (K := K) n
  have h1 : Measurable (fun z : T => z.1.1.1) := by fun_prop
  have h2 : Measurable (fun z : T => gaussianObserveSplit S U D A R hD n (z.1.1.2,z.2.1)) :=
    (measurable_gaussianObserveSplit S U D A R hD n).comp (by fun_prop)
  have h3 : Measurable (fun z : T => rawJoin n (z.1.2,z.2.2)) :=
    (measurable_rawJoin n).comp (by fun_prop)
  exact (h1.prodMk h2).prodMk h3


/-- Countable same-set hitting for actual phase, raw words and the original
primitive Gaussian observations, on their one common three-role terminal. -/
theorem productTerminal_sameSet (C : GaussianHeadCoefficients S U D A V W R)
    (X : Fin 3 → (ℕ → ℝ) → GaussianTerm S U D A R C) (hXm : ∀ j, Measurable (X j))
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : RoleProjectedMarginals S U D A V W R ν)
    (hX : ∀ j, (Subtype.val ∘ X j) =ᵐ[(ν : Measure (ℕ → ℝ))] gaussianHeadPath S U D A V W R j)
    (hγ : ∀ j, (ν : Measure (ℕ → ℝ)).map (X j) = (ν : Measure (ℕ → ℝ)).map (X 0))
    (hU : (U : Filter ℕ) ≤ atTop) (hF : Function.Injective F) (hP : ∀ s, (fun _ => s) ∈ P)
    (hD : ∀ k, 0 < D k) (Q : Set (ProductTerminalObservation (G := G) (K := K))) (hQ : MeasurableSet Q)
    (hpos : 0 < (productTerminalMarginalLaw S U D A R (G := G) C ((ν : Measure (ℕ → ℝ)).map (X 0)))
      (productTerminalObserve S U D A R C hD ⁻¹' Q)) :
    0 < (productTerminalJointLaw F P ν) {x | ∀ j,
      productTerminalObserve S U D A R C hD (productTerminalRole S U D A R F P C X j x) ∈ Q} := by
  let γ := (ν : Measure (ℕ → ℝ)).map (X 0)
  have : IsProbabilityMeasure γ := (Measure.isProbabilityMeasure_map_iff (hXm 0).aemeasurable).mpr inferInstance
  let μ := productTerminalMarginalLaw S U D A R (G := G) C γ
  let η := productTerminalJointLaw F P ν
  have : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (productTerminalMarginalLaw S U D A R (G := G) C γ))
  have : IsProbabilityMeasure η := inferInstanceAs (IsProbabilityMeasure (productTerminalJointLaw F P ν))
  let Y := productTerminalRole S U D A R F P C X
  have hY (j : Fin 3) : MeasurePreserving (Y j) η μ :=
    measurePreserving_productTerminalRole S U D A R F P C ν γ X (fun l => ⟨hXm l,hγ l⟩) hF hP j
  let p := productTerminalHead S U D A R (G := G) C
  let t := productTerminalTail S U D A R (G := G) C hD
  let q := productTerminalJointHead S U D A R F P C X
  have hp := measurable_productTerminalHead S U D A R (G := G) C
  have ht := measurable_productTerminalTail S U D A R (G := G) C hD
  have hq (n : ℕ) : Measurable (q n) := Measurable.of_eval fun j => (hp n).comp (hY j).measurable
  let r := productTerminalTransition S U D A R (G := G) C
  have hr := measurable_productTerminalTransition S U D A R (G := G) C
  let A' := observedPrefixFiltration p hp r hr (productTerminalHead_transition S U D A R C)
  let J' := observedPrefixFiltration q hq (fun n l h f j => r n l h (f j))
    (fun n l h => Measurable.of_eval fun j => (hr n l h).comp (measurable_pi_apply j))
    (productTerminalJointHead_transition S U D A R F P C X)
  have hA' : (⨆ n, A' n) = (inferInstance :
      MeasurableSpace (ProductTerminalMargin S U D A R (G := G) C)) :=
    productTerminalHead_exhausts S U D A R C
  have hI := productTerminalJointHead_indep S U D A R F P C X hXm ν hν hX hU hD
  have hmarg (n : ℕ) : IndepFun (p n) (t n) μ :=
    indepFun_push_preserving η μ (Y 0) (hY 0) (p n) (t n) (hp n) (ht n)
      ((hI n 0).comp (measurable_pi_apply 0) measurable_id)
  have hall (u : Fin 3 → Prop) : (∀ j, u j) ↔ (u 0 ∧ u 1) ∧ u 2 := by
    refine ⟨fun h => ⟨⟨h 0,h 1⟩,h 2⟩,?_⟩
    intro h j
    fin_cases j
    · exact h.1.1
    · exact h.1.2
    · exact h.2
  have hHit (n : ℕ) (B : Set _) (hB : MeasurableSet[A' n] B) (hpos : 0 < μ B) :
      0 < η (Y 0 ⁻¹' B ∩ Y 1 ⁻¹' B ∩ Y 2 ⁻¹' B) := by
    obtain ⟨E,hE,rfl⟩ := hB
    have he := productTerminal_finite_sameSet S U D A R F P C X hXm ν hν hX hU hF hP n E hE hpos
    simp only [hall] at he
    exact he
  let O := productTerminalObserve S U D A R (G := G) C hD
  let O' := productTerminalObserveSplit S U D A R (G := G) hD
  have hrec (n : ℕ) (x : ProductTerminalMargin S U D A R (G := G) C) :
      O' n (p n x,t n x) = O x := by
    change ((x.1.1,gaussianObserveSplit S U D A R hD n (x.1.2.val n,
      gaussianTerminalTail S U D A R C hD n x.1.2)),rawJoin n (rawPrefix n x.2,rawTail n x.2)) =
      ((x.1.1,gaussianTerminalOriginal S U D A R C hD x.1.2),x.2)
    rw [gaussianObserveSplit_recovers,rawJoin_recovers]
  have hH := sameSetHit_of_independent_observations μ η A' J' hA' Y hY _ _ _ p t q hp ht hq
    (fun _ => rfl) (fun _ => rfl) (fun _ j x => x j) (fun _ j => measurable_pi_apply j)
    (fun _ _ => rfl) hmarg hI hHit (O ⁻¹' Q)
    ((measurable_productTerminalObserve S U D A R C hD) hQ) hpos
    (fun n => O' n ⁻¹' Q) (fun n => (measurable_productTerminalObserveSplit S U D A R hD n) hQ)
    (fun n => Filter.Eventually.of_forall fun x => by
      change O' n (p n x,t n x) ∈ Q ↔ O x ∈ Q
      rw [hrec])
  simp only [hall]
  exact hH

#print axioms productTerminal_sameSet
end Green17.PhaseHaar
