module
public import Green17.PhysicalGaussianFlatten

public section
open MeasureTheory ProbabilityTheory WithLp Matrix
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct

variable (N : ℕ → ℕ) {m i : ℕ}
@[expose] def physicalPrefixMask (m : ℕ) (s : Fin (N i)) : Bool := if s.val < m then false else true

@[expose] def hybridBlockCast {b c : Bool} (h : b = c) :
    JointHybridBlock b → JointHybridBlock c := h ▸ id

theorem hybridBlockCast_preserving {b c : Bool} (h : b = c) :
    MeasurePreserving (hybridBlockCast h) (jointHybridBlockMeasure b) (jointHybridBlockMeasure c) := by
  cases h
  exact MeasurePreserving.id _

theorem physicalPrefixMask_head (hm : m ≤ N i) (s : Fin m) :
    physicalPrefixMask N m (Fin.castLE hm s) = false := by
  simp [physicalPrefixMask,s.isLt]

theorem physicalPrefixMask_tail (s : physicalTailSites N m i) :
    physicalPrefixMask N m s.val = true := by
  unfold physicalPrefixMask
  exact ite_eq_right (Nat.not_lt_of_ge s.property)

@[expose] noncomputable def physicalPrefixProductMap (hm : m ≤ N i)
    (z : (Fin m → ternaryPhaseSupport) × (physicalTailSites N m i → EuclideanSpace ℝ ternaryPhaseSupport)) :
      (s : Fin (N i)) → JointHybridBlock (physicalPrefixMask N m s) :=
  MeasurableEquiv.piCongrLeft (fun s => JointHybridBlock (physicalPrefixMask N m s)) (physicalSiteSplit N hm).symm
    ((MeasurableEquiv.sumPiEquivProdPi
      (fun v => JointHybridBlock (physicalPrefixMask N m ((physicalSiteSplit N hm).symm v)))).symm
      ((fun s => hybridBlockCast (physicalPrefixMask_head N hm s).symm (z.1 s)),
      (fun s => hybridBlockCast (physicalPrefixMask_tail N s).symm (z.2 s))))

/-- The literal finite hybrid used in the replacement theorem has exactly the
product of a true ternary prefix and independent Gaussian site blocks. -/
theorem physicalPrefixProductMap_preserving (hm : m ≤ N i) :
    MeasurePreserving (physicalPrefixProductMap N hm)
      ((Measure.pi fun _ : Fin m => (ternaryPhaseProbability : Measure ternaryPhaseSupport)).prod
        (Measure.pi fun _ : physicalTailSites N m i => stdGaussian (EuclideanSpace ℝ ternaryPhaseSupport)))
      (jointHybridLaw (physicalPrefixMask N m)) := by
  let e := physicalSiteSplit N hm
  let X (s : Fin (N i)) := JointHybridBlock (physicalPrefixMask N m s)
  let μ (s : Fin (N i)) := jointHybridBlockMeasure (physicalPrefixMask N m s)
  let q := measurePreserving_piCongrLeft (α := X) μ e.symm
  let p := measurePreserving_sumPiEquivProdPi_symm (fun v => μ (e.symm v))
  let hL := measurePreserving_pi
    (fun _ : Fin m => (ternaryPhaseProbability : Measure ternaryPhaseSupport))
    (fun s : Fin m => μ (e.symm (.inl s)))
    (fun s => hybridBlockCast_preserving (physicalPrefixMask_head N hm s).symm)
  let hR := measurePreserving_pi
    (fun _ : physicalTailSites N m i => stdGaussian (EuclideanSpace ℝ ternaryPhaseSupport))
    (fun s : physicalTailSites N m i => μ (e.symm (.inr s)))
    (fun s => hybridBlockCast_preserving (physicalPrefixMask_tail N s).symm)
  exact q.comp (p.comp (hL.prod hR))

theorem roleMode_blockCast {b c : Bool} (h : b = c) (j k : Fin 3) (x : JointHybridBlock b) :
    roleHybridSiteMode c k (jointHybridRole c j (hybridBlockCast h x)) =
      roleHybridSiteMode b k (jointHybridRole b j x) := by cases h; rfl

theorem physicalPrefixProductMap_head (hm : m ≤ N i)
    (z : (Fin m → ternaryPhaseSupport) × (physicalTailSites N m i → EuclideanSpace ℝ ternaryPhaseSupport))
    (s : Fin m) :
    physicalPrefixProductMap N hm z (Fin.castLE hm s) =
      hybridBlockCast (physicalPrefixMask_head N hm s).symm (z.1 s) := by
  unfold physicalPrefixProductMap
  change MeasurableEquiv.piCongrLeft _ (physicalSiteSplit N hm).symm _
      ((physicalSiteSplit N hm).symm (.inl s)) = _
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

theorem physicalPrefixProductMap_tail (hm : m ≤ N i)
    (z : (Fin m → ternaryPhaseSupport) × (physicalTailSites N m i → EuclideanSpace ℝ ternaryPhaseSupport))
    (s : physicalTailSites N m i) :
    physicalPrefixProductMap N hm z (s.val) =
      hybridBlockCast (physicalPrefixMask_tail N s).symm (z.2 s) := by
  unfold physicalPrefixProductMap
  change MeasurableEquiv.piCongrLeft _ (physicalSiteSplit N hm).symm _
      ((physicalSiteSplit N hm).symm (.inr s)) = _
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

#print axioms physicalPrefixProductMap_preserving
end Green17.PhaseHaar
