module
public import Green17.ResidualFeatureCoherence
public import Green17.RawTerminalRoles

public section
open MeasureTheory Filter
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.PrefixHitting

abbrev JointRawResidualSpace := (ℕ → ℝ) × (ℕ → ternaryPhaseSupport)
abbrev ResidualWord (b : Bool) := RoleRawSpace (ℕ → ℝ) b

@[expose] def fullTernaryTerminalRead (j : Fin 3) (x : JointRawResidualSpace) : ResidualWord false :=
  (residualRoleRead j x.1,rawWordRole j x.2)

@[expose] noncomputable def mixedTernaryTerminalRead (m : ℕ) (j : Fin 3) (x : JointRawResidualSpace) :
    (Fin m → Fin 3) × ((ℕ → ℝ) × GaussianRawTail m) :=
  (rawPrefix m (rawWordRole j x.2),residualLaterPairRead m j x.1)

variable (ξ γ : Measure (ℕ → ℝ)) [IsProbabilityMeasure ξ] [IsProbabilityMeasure γ]

theorem rawWordRole_preserving (j : Fin 3) :
    MeasurePreserving (rawWordRole j) rawJointWordLaw
      (Measure.infinitePi fun _ : ℕ => ternaryRoleMeasure) := by
  have h : rawSingleMarginal = ternaryRoleMeasure := ternaryPhase_role_marginal 0
  simpa only [rawMarginalWordLaw,h] using measurePreserving_rawWordRole j

theorem fullTernaryTerminalRead_preserving (j : Fin 3)
    (hLaw : MeasurePreserving (residualRoleProductRead j) ξ (roleRawProd γ true)) :
    MeasurePreserving (fullTernaryTerminalRead j) (ξ.prod rawJointWordLaw) (roleRawProd γ false) :=
  ((measurePreserving_fst (μ := γ)
    (ν := Measure.infinitePi fun _ : ℕ => gaussianPairMeasure)).comp hLaw).prod (rawWordRole_preserving j)

theorem mixedTernaryTerminalRead_preserving (m : ℕ) (j : Fin 3)
    (hLaw : MeasurePreserving (residualRoleProductRead j) ξ (roleRawProd γ true)) :
    MeasurePreserving (mixedTernaryTerminalRead m j) (ξ.prod rawJointWordLaw) (hybridRawMeasure γ false m) := by
  let α := Measure.pi (fun _ : Fin m => ternaryRoleMeasure)
  let β := γ.prod (rawLaterLaw gaussianPairMeasure m)
  have hP : MeasurePreserving (rawPrefix (B := Fin 3) m)
      (Measure.infinitePi fun _ : ℕ => ternaryRoleMeasure) α :=
    ⟨measurable_rawPrefix m,infiniteRawPrefix_map _ m⟩
  let t := (residueLaterProjection_preserving γ m).comp hLaw
  exact (Measure.measurePreserving_swap (μ := β) (ν := α)).comp
    (t.prod (hP.comp (rawWordRole_preserving j)))

#print axioms fullTernaryTerminalRead_preserving
#print axioms mixedTernaryTerminalRead_preserving
end Green17.PhaseHaar
