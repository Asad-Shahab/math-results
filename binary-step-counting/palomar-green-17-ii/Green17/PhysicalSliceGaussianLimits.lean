module
public import Green17.PhysicalComplementSlices

public section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct

variable (N : ℕ → ℕ)
variable (c : ℕ → ∀ i, (Fin (N i) → Fin 3) → ℝ)
variable (h : ∀ m, ℕ → Fin m → Fin 3)
variable (d : ℕ → ℕ)

@[expose] noncomputable def physicalComplementSliceL2 (m r i : ℕ) :
    (LocalComplementSpace N m i → ℝ) →₂[std (LocalComplementSpace N m i)] ℝ :=
  siteGaussianPolynomialL2 (fun i => physicalTailSites N m i) (d r)
    (physicalComplementSlice N (c r) (h m r)) i

theorem physicalComplementSliceL2_graded (m r : ℕ) :
    UniformlyGraded (LocalComplementSpace N m) (physicalComplementSliceL2 N c h d m r) :=
  siteGaussianPolynomial_uniformlyGraded _ _ _

theorem physicalComplementSliceL2_bound
    (R : ℕ → ℝ) (hR0 : ∀ r, 0 ≤ R r)
    (hR : ∀ r i, (∑ w, (c r i w)^2) ≤ (R r)^2) (m r i : ℕ) :
    ‖physicalComplementSliceL2 N c h d m r i‖ ≤ R r := by
  classical
  have H : ‖physicalComplementSliceL2 N c h d m r i‖^2 ≤ (R r)^2 := by
    unfold physicalComplementSliceL2
    rw [siteGaussianPolynomial_energy]
    refine le_trans ?_ ((physicalComplementSlice_energy N (c r) (h m r) i).trans (hR r i))
    have he := Finset.sum_subtype_eq_sum_filter
      (s := (Finset.univ : Finset (physicalTailSites N m i → Fin 3)))
      (p := fun w => siteModeDegree w ≤ d r)
      (fun w => (physicalComplementSlice N (c r) (h m r) i w)^2)
    rw [Finset.subtype_univ] at he
    rw [he]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  nlinarith [hR0 r, norm_nonneg (physicalComplementSliceL2 N c h d m r i)]

theorem physicalComplementSliceL2_ae
    (hd : ∀ r i w, d r < siteModeDegree w → c r i w = 0) (m r i : ℕ) :
    (physicalComplementSliceL2 N c h d m r i : (LocalComplementSpace N m i → ℝ) → ℝ)
      =ᵐ[std (LocalComplementSpace N m i)] fun x =>
        ∑ w, physicalComplementSlice N (c r) (h m r) i w * siteGaussianMode w x := by
  unfold physicalComplementSliceL2
  refine siteGaussianPolynomialL2_ae (fun i => physicalTailSites N m i) (d r)
    (physicalComplementSlice N (c r) (h m r)) i ?_
  intro w hw
  exact hd r i _ (hw.trans_le (physicalSplice_tail_degree_le N (h m r) w))

set_option maxHeartbeats 800000 in
/-- Every physical complement coefficient has a joint characteristic limit,
in one catalogue for all cutoff sizes, head words and roles. -/
theorem physicalSlices_jointPhase_limit
    (hN : ∀ i, 0 < N i) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (R : ℕ → ℝ) (hR0 : ∀ r, 0 ≤ R r)
    (hR : ∀ r i, (∑ w, (c r i w)^2) ≤ (R r)^2)
    (q : ℕ → ℕ × ℕ × Fin 3) :
    ∃ (F : ∀ m, ℕ → PrimitiveFiniteForm U (LocalComplementSpace N m))
      (ν : ProbabilityMeasure (ℕ → ℝ))
      (Z : ℕ → ((ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ)),
      let b (m : ℕ) := fun a => physicalPadForm N U m (F m a)
      GlobalPhysicalMarginals N hN U (fun _ => ℕ) (fun m => catalogueDegrees U (FullRoleSpace N) (b m))
        (fun m => catalogueFamilies U (FullRoleSpace N) (b m)) ν ∧
      (∀ r, Z r ∈ Set.range (wickRestrictLp (complementRoleCoordinates (q r).1 (q r).2.2)
        (ν : Measure (ℕ → ℝ)))) ∧
      ∀ (s : Finset ℕ) (β : ℕ → ℝ) (t : ℝ),
        Tendsto (fun i => ∫ x, smoothPhase t
          ((∑ r ∈ s, β r • complementPhysicalRole N (physicalComplementSliceL2 N c h d) (q r).1 (q r).2.1 (q r).2.2 i) x)
          ∂std (FullAtomSpace N i)) (U : Filter ℕ)
          (𝓝 (∫ x, smoothPhase t ((∑ r ∈ s, β r • Z r) x) ∂(ν : Measure (ℕ → ℝ)))) :=
  globalComplement_jointPhase_limit N hN U (physicalComplementSliceL2 N c h d) hU
    (physicalComplementSliceL2_graded N c h d) (fun _ r => R r)
    (fun m r i => physicalComplementSliceL2_bound N c h d R hR0 hR m r i) q

#print axioms physicalSlices_jointPhase_limit
#print axioms physicalComplementSliceL2_bound
#print axioms physicalComplementSliceL2_ae
end Green17.PhaseHaar
