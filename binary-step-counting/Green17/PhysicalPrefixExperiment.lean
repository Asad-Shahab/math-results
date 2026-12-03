module
public import Green17.PhysicalPrefixProductLaw
public import Green17.PhysicalHybridPrefixRead

public section
open MeasureTheory ProbabilityTheory WithLp Matrix
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct

variable (N : ℕ → ℕ) {m i : ℕ}
@[expose] noncomputable def physicalPrefixGaussianTail (x : FullAtomSpace N i → ℝ)
    (s : physicalTailSites N m i) : EuclideanSpace ℝ ternaryPhaseSupport :=
  toLp 2 (fun b => x (s.val,b))

theorem physicalPrefixGaussianTail_preserving :
    MeasurePreserving (physicalPrefixGaussianTail N (m := m) (i := i))
      (std (FullAtomSpace N i))
      (Measure.pi fun _ : physicalTailSites N m i => stdGaussian (EuclideanSpace ℝ ternaryPhaseSupport)) := by
  let μ (_ : Fin (N i)) := stdGaussian (EuclideanSpace ℝ ternaryPhaseSupport)
  let Q (s : Fin (N i)) := s ∈ physicalTailSites N m i
  let h := measurePreserving_piEquivPiSubtypeProd μ Q
  let hF := measurePreserving_fst (μ := Measure.pi fun s : Subtype Q => μ s)
    (ν := Measure.pi fun s : {s // ¬Q s} => μ s)
  exact (hF.comp h).comp std_gaussian_bySite

theorem gaussianRole_literalMode {S : Type*} [Fintype S] [DecidableEq S]
    (j k : Fin 3) (x : S × ternaryPhaseSupport → ℝ) (s : S) :
    roleHybridSiteMode true k (jointHybridRole true j (toLp 2 (fun b => x (s,b)))) =
      if k = 0 then 1 else (((ternaryRoleSite S j)ᵀ *ᵥ x) (s,siteModeComponent k)) := by
  change gaussianPairMode k
    (MeasurableEquiv.finTwoArrow
      (((ternaryRoleGaussianMatrix j)ᵀ) *ᵥ (fun b => x (s,b)))) = _
  rw [ternaryRoleSite,siteBlockLift_transpose,siteBlockLift_mulVec_at]
  fin_cases k <;> simp [gaussianPairMode, siteModeComponent] <;> rfl

/-- Identification of the same actual finite hybrid on both sides of the
replacement and limiting arguments, with no assertion about the final limit. -/
theorem physicalPrefixExperiment_polynomial (hm : m ≤ N i)
    (a : Fin m → ternaryPhaseSupport) (x : FullAtomSpace N i → ℝ)
    (j : Fin 3) (c : (Fin (N i) → Fin 3) → ℝ) :
    jointHybridPolynomial (physicalPrefixMask N m) j c
      (physicalPrefixProductMap N hm (a, physicalPrefixGaussianTail N x)) =
      physicalTernaryPrefixPolynomial N a j c x := by
  unfold jointHybridPolynomial hybridRowPolynomial physicalTernaryPrefixPolynomial
  apply Finset.sum_congr rfl
  intro w _
  congr 1
  apply Finset.prod_congr rfl
  intro s _
  obtain ⟨u, rfl⟩ := (physicalSiteSplit N hm).symm.surjective s
  cases u with
  | inl s =>
    change roleHybridSiteMode (physicalPrefixMask N m (Fin.castLE hm s)) _
      (jointHybridRole _ j (physicalPrefixProductMap N hm _ (Fin.castLE hm s))) =
      physicalTernaryPrefixMode N a j x (Fin.castLE hm s) (w (Fin.castLE hm s))
    rw [physicalPrefixProductMap_head,roleMode_blockCast]
    unfold physicalTernaryPrefixMode
    have hs : (Fin.castLE hm s).val < m := s.isLt
    rw [dite_eq_left hs]
    rfl
  | inr s =>
    change roleHybridSiteMode (physicalPrefixMask N m s.val) _
      (jointHybridRole _ j (physicalPrefixProductMap N hm _ s.val)) =
      physicalTernaryPrefixMode N a j x s.val (w s.val)
    rw [physicalPrefixProductMap_tail,roleMode_blockCast]
    unfold physicalTernaryPrefixMode
    rw [dite_eq_right (Nat.not_lt_of_ge s.property)]
    exact gaussianRole_literalMode j (w s.val) x s.val

#print axioms physicalPrefixGaussianTail_preserving
#print axioms physicalPrefixExperiment_polynomial
end Green17.PhaseHaar
