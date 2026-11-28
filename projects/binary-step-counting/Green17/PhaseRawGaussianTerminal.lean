module
public import Green17.ProjectedGaussianTerminal
public import Green17.RawTerminalRoles
public import Green17.ObservedPrefixFiltration
public import Green17.IndependentHeadProducts
public import Green17.IndependentObservedHitting

public section
open MeasureTheory ProbabilityTheory Filter Set
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.PrefixHitting

variable {K : Type} [Encodable K]
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ)
variable (D : K → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
variable (R : RoleProjectionData S U D A (originalWindowGenerators S U D A) originalWindowSizes)

local notation "V" => originalWindowGenerators S U D A
local notation "W" => originalWindowSizes

variable {G B L : Type*} [AddCommGroup G] [Countable G] [AddCommGroup B]
variable (F : G →+ (L → B)) (P : Set (Fin 3 → L))

abbrev PhaseMargin := phaseDual (⊥ : AddSubgroup G)
abbrev PhaseJoint := phaseDual (phaseResonance F P)

abbrev GaussianTerm (C : GaussianHeadCoefficients S U D A V W R) :=
  GaussianCompatibleHeadPath S U D A V W R C

abbrev ProductTerminalMargin (C : GaussianHeadCoefficients S U D A V W R) :=
  ((PhaseMargin (G := G) × GaussianTerm S U D A R C) × (ℕ → Fin 3))

abbrev ProductTerminalJoint :=
  ((PhaseJoint F P × (ℕ → ℝ)) × (ℕ → ternaryPhaseSupport))

@[expose] noncomputable def productTerminalJointLaw (ν : ProbabilityMeasure (ℕ → ℝ)) :
    Measure (ProductTerminalJoint F P) :=
  ((phaseHaar (phaseResonance F P)).prod (ν : Measure (ℕ → ℝ))).prod rawJointWordLaw

instance productTerminalJointProbability (ν : ProbabilityMeasure (ℕ → ℝ)) :
    IsProbabilityMeasure (productTerminalJointLaw F P ν) :=
  inferInstanceAs (IsProbabilityMeasure (((phaseHaar (phaseResonance F P)).prod
    (ν : Measure (ℕ → ℝ))).prod rawJointWordLaw))

@[expose] noncomputable def productTerminalMarginalLaw (C : GaussianHeadCoefficients S U D A V W R)
    (γ : Measure (GaussianTerm S U D A R C)) :
    Measure (ProductTerminalMargin S U D A R (G := G) C) :=
  ((phaseHaar (⊥ : AddSubgroup G)).prod γ).prod rawMarginalWordLaw

instance productTerminalMarginalProbability (C : GaussianHeadCoefficients S U D A V W R)
    (γ : Measure (GaussianTerm S U D A R C)) [IsProbabilityMeasure γ] :
    IsProbabilityMeasure (productTerminalMarginalLaw S U D A R (G := G) C γ) :=
  inferInstanceAs (IsProbabilityMeasure (((phaseHaar (⊥ : AddSubgroup G)).prod γ).prod rawMarginalWordLaw))

@[expose] noncomputable def productTerminalRole (C : GaussianHeadCoefficients S U D A V W R)
    (X : Fin 3 → (ℕ → ℝ) → GaussianTerm S U D A R C) (j : Fin 3) :
    ProductTerminalJoint F P → ProductTerminalMargin S U D A R (G := G) C :=
  Prod.map (Prod.map (phaseRole F P j) (X j)) (rawWordRole j)

theorem measurePreserving_productTerminalRole (C : GaussianHeadCoefficients S U D A V W R)
    (ν : ProbabilityMeasure (ℕ → ℝ)) (γ : Measure (GaussianTerm S U D A R C))
    [IsProbabilityMeasure γ] (X : Fin 3 → (ℕ → ℝ) → GaussianTerm S U D A R C)
    (hX : ∀ j, MeasurePreserving (X j) (ν : Measure (ℕ → ℝ)) γ)
    (hF : Function.Injective F) (hP : ∀ s, (fun _ => s) ∈ P) (j : Fin 3) :
    MeasurePreserving (productTerminalRole S U D A R F P C X j) (productTerminalJointLaw F P ν)
      (productTerminalMarginalLaw S U D A R (G := G) C γ) := by
  have hφ : MeasurePreserving (phaseRole F P j) (phaseHaar (phaseResonance F P))
      (phaseHaar (⊥ : AddSubgroup G)) :=
    ⟨(continuous_pullbackPhase _ _ _ _).measurable,map_phaseRole_haar F hF P hP j⟩
  exact (hφ.prod (hX j)).prod (measurePreserving_rawWordRole j)

abbrev ProductTerminalHead (n : ℕ) :=
  (PhaseMargin (G := G) × (RoleProjectedHead S U D A V W R n → ℝ)) × (Fin n → Fin 3)

abbrev ProductTerminalTail (n : ℕ) := (K → ℝ) × ({i : ℕ // n ≤ i} → Fin 3)

@[expose] noncomputable def productTerminalHead (C : GaussianHeadCoefficients S U D A V W R) (n : ℕ) :
    ProductTerminalMargin S U D A R (G := G) C → ProductTerminalHead S U D A R (G := G) n :=
  Prod.map (Prod.map id (compatibleHead (gaussianHeadTransition S U D A V W R C) n)) (rawPrefix n)

theorem measurable_productTerminalHead (C : GaussianHeadCoefficients S U D A V W R) (n : ℕ) :
    Measurable (productTerminalHead S U D A R (G := G) C n) :=
  (measurable_id.prodMap (measurable_compatibleHead (gaussianHeadTransition S U D A V W R C) n)).prodMap
    (measurable_rawPrefix n)

@[expose] noncomputable def productTerminalTail (C : GaussianHeadCoefficients S U D A V W R)
    (hD : ∀ k, 0 < D k) (n : ℕ) :
    ProductTerminalMargin S U D A R (G := G) C → ProductTerminalTail (K := K) n :=
  Prod.map (gaussianTerminalTail S U D A R C hD n ∘ Prod.snd) (rawTail n)

theorem measurable_productTerminalTail (C : GaussianHeadCoefficients S U D A V W R)
    (hD : ∀ k, 0 < D k) (n : ℕ) :
    Measurable (productTerminalTail S U D A R (G := G) C hD n) :=
  ((measurable_gaussianTerminalTail S U D A R C hD n).comp measurable_snd).prodMap (measurable_rawTail n)

@[expose] noncomputable def productTerminalTransition (C : GaussianHeadCoefficients S U D A V W R)
    (n l : ℕ) (h : n ≤ l) :
    ProductTerminalHead S U D A R (G := G) l → ProductTerminalHead S U D A R (G := G) n :=
  Prod.map (Prod.map id (gaussianHeadTransition S U D A V W R C n l h)) (rawPrefixTransition n l h)

theorem measurable_productTerminalTransition (C : GaussianHeadCoefficients S U D A V W R)
    (n l : ℕ) (h : n ≤ l) : Measurable (productTerminalTransition S U D A R (G := G) C n l h) :=
  (measurable_id.prodMap (measurable_gaussianHeadTransition S U D A V W R C n l h)).prodMap
    (measurable_rawPrefixTransition n l h)

theorem productTerminalHead_transition (C : GaussianHeadCoefficients S U D A V W R)
    (n l : ℕ) (h : n ≤ l) :
    productTerminalHead S U D A R (G := G) C n =
      productTerminalTransition S U D A R (G := G) C n l h ∘ productTerminalHead S U D A R (G := G) C l := by
  funext p
  change ((p.1.1,p.1.2.val n),rawPrefix n p.2) =
    ((p.1.1,gaussianHeadTransition S U D A V W R C n l h (p.1.2.val l)),rawPrefix n p.2)
  rw [p.1.2.property n l h]

theorem productTerminalHead_exhausts (C : GaussianHeadCoefficients S U D A V W R) :
    (⨆ n, MeasurableSpace.comap (productTerminalHead S U D A R (G := G) C n) inferInstance) =
      (inferInstance : MeasurableSpace (ProductTerminalMargin S U D A R (G := G) C)) :=
  observations_prod_exhaust _ _
    (observations_prod_exhaust _ _ observations_id_exhaust
      (compatibleHeadFiltration_exhausts _ (measurable_gaussianHeadTransition S U D A V W R C))) rawPrefix_exhaust

#print axioms measurePreserving_productTerminalRole
#print axioms productTerminalHead_exhausts
end Green17.PhaseHaar
