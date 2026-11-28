module
public import Green17.GaussianSameRoleGram
public import Green17.PhysicalRawTailExpansion

public section
open MeasureTheory Filter Matrix
open scoped InnerProductSpace Topology
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

abbrev GlobalResidualLabel := PhysicalResidualLabel ℕ ComplementResidualIndex

@[expose] def rawResidualOriginalLabel (m k : ℕ) : GlobalResidualLabel := .inr (.inl (.inl (m,k)))
@[expose] def rawResidualProjectedLabel (m k : ℕ) : GlobalResidualLabel := .inr (.inr (.inl (m,k)))

@[expose] def residualTailCoordinates (m : ℕ) (j : Fin 3) : Set ℕ :=
  Set.range (fun k : ComplementResidualIndex =>
    ternaryMixedRoleLabel (Sum.inr (Sum.inr k) : GlobalResidualLabel) j) ∪
  Set.range (fun p : {p : ℕ × Fin 2 // m ≤ p.1} =>
    ternaryMixedRoleLabel (Sum.inl p.val : GlobalResidualLabel) j)

variable (N : ℕ → ℕ) (hN : ∀ i, 0 < N i) (U : Ultrafilter ℕ)
variable (hU : (U : Filter ℕ) ≤ atTop)
variable (d : ℕ → ℕ → ℕ) (A : ∀ m k, GradeFamilies (FullRoleSpace N) (d m k))
local notation "S" => (fun i => Fin (N i))
local notation "D" => (physicalResidualDegree (J := ℕ) (complementResidualDegree d))
local notation "B" => (physicalResidualCatalogue S U hU (globalPhysicalSite N hN)
  (complementResidualDegree d) (complementResidualFamily N d A))

theorem physicalResidualFamily_transport_one (m k : ℕ) (hd : d m k = 1) :
    transportGradeFamilies (FullRoleSpace N) hd
      (physicalResidualFamily S U hU (globalPhysicalSite N hN) (A m k)) =
    physicalResidualFamily S U hU (globalPhysicalSite N hN)
      (transportGradeFamilies (FullRoleSpace N) hd (A m k)) := by
  generalize A m k = a
  revert hd a
  generalize d m k = e
  intro h a
  subst e
  rfl

set_option maxHeartbeats 1000000 in
/-- Every old complement coordinate, read in the larger process, depends
only on same-role residual coordinates and raw sites after its cutoff. -/
theorem physicalResidual_originalCoordinate_supported
    (hGrow : Tendsto N (U : Filter ℕ) atTop)
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : TernaryMixedRoleMarginals S U D B ν)
    (m k : ℕ) (j : Fin 3)
    (hA : ∀ᶠ i in (U : Filter ℕ), gradeSiteSupported (physicalTailSites N m i) ((A m k).val i)) :
    sameRoleLpCoordinate S U D B ν hν j (rawResidualOriginalLabel m k) ∈
      Set.range (wickRestrictLp (residualTailCoordinates m j) (ν : Measure (ℕ → ℝ))) := by
  classical
  let E : ℕ → ℕ := ternaryMixedRoleDegree D
  let C : ∀ k, GradeFamilies (FullAtomSpace N) (E k) := ternaryMixedRoleCatalogue S D B
  let K : ℕ → ℕ → ℝ := primitiveListCovariance _ U E C
  let hK := primitiveCoordinateLaws _ U E C ν hν
  let old := rawResidualOriginalLabel m k
  let new := rawResidualProjectedLabel m k
  let X := sameRoleLpCoordinate S U D B ν hν j
  have hnew : ternaryMixedRoleLabel new j ∈ residualTailCoordinates m j := Or.inl ⟨.inl (m,k),rfl⟩
  by_cases hd : d m k = 1
  · let map : Bool ⊕ (ℕ × Fin 2) → GlobalResidualLabel
      | .inl true => old
      | .inl false => new
      | .inr p => .inl p
    have hdeg (p : Bool ⊕ (ℕ × Fin 2)) : D (map p) = 1 := by
      rcases p with (b | p)
      · cases b <;> exact hd
      · exact rfl
    let v (p : Bool ⊕ (ℕ × Fin 2)) :=
      gradeClass _ U 1 (transportGradeFamilies _ (hdeg p) (B (map p)))
    let x (p : Bool ⊕ (ℕ × Fin 2)) := X (map p)
    have hg (p q : Bool ⊕ (ℕ × Fin 2)) : ⟪v p,v q⟫_ℝ = ⟪x p,x q⟫_ℝ :=
      (sameRoleLpCoordinate_degreeOne_inner S U hU D B ν hν j _ _ (hdeg p) (hdeg q)).symm
    let a := transportGradeFamilies (FullRoleSpace N) hd (A m k)
    have ha : ∀ᶠ i in (U : Filter ℕ), gradeSiteSupported (physicalTailSites N m i) (a.val i) := by
      have H {e : ℕ} (u : GradeFamilies (FullRoleSpace N) e) (h : e = 1) :
          (∀ᶠ i in (U : Filter ℕ), gradeSiteSupported (physicalTailSites N m i) (u.val i)) →
          ∀ᶠ i in (U : Filter ℕ), gradeSiteSupported (physicalTailSites N m i)
            ((transportGradeFamilies _ h u).val i) := by subst e; exact id
      exact H (A m k) hd hA
    let aCoeff (p : ℕ × Fin 2) := if m ≤ p.1 then
      ⟪globalPhysicalRawVector N hN U p,gradeClass _ U 1 a⟫_ℝ else 0
    have hv : v (.inl false) = physicalRawResidual S U (globalPhysicalSite N hN) (gradeClass _ U 1 a) := by
      change gradeClass _ U 1 (transportGradeFamilies _ hd
        (physicalResidualFamily S U hU (globalPhysicalSite N hN) (A m k))) = _
      rw [physicalResidualFamily_transport_one N hN U hU d A m k hd,physicalResidualFamily_one]
    have hgs := globalPhysicalRawVector_complement_hasSum N hN U hU hGrow a ha
    have hvs : HasSum (fun p => aCoeff p • v (.inr p)) (v (.inl true)-v (.inl false)) := by
      rw [hv]
      convert hgs using 1
      · funext p
        by_cases h : m ≤ p.1 <;> simp only [aCoeff,h,ite_true,ite_false,zero_smul] <;> rfl
      · rfl
    have H := gramDifferenceSeries_hasSum_transfer v x hg aCoeff hvs
    exact gaussianCoordinate_residual_series_support ν K hK (residualTailCoordinates m j)
      (ternaryMixedRoleLabel new j) (ternaryMixedRoleLabel old j)
      (fun p => ternaryMixedRoleLabel (Sum.inl p : GlobalResidualLabel) j) aCoeff hnew
      (fun p hp => Or.inr ⟨⟨p,by by_contra hh; exact hp (if_neg hh)⟩,rfl⟩) H
  · have he : X old = X new := sameRoleLpCoordinate_eq_of_family_eq S U hU D B ν hν j
      old new rfl (by
        change A m k = physicalResidualFamily S U hU (globalPhysicalSite N hN) (A m k)
        rw [physicalResidualFamily_ne_one S U hU _ hd])
    change X old ∈ _
    rw [he]
    exact gaussianCoordinateL2_mem_range ν K hK _ _ hnew

#print axioms physicalResidual_originalCoordinate_supported
end Green17.PhaseHaar
