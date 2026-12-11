module
public import Green17.PhysicalHybridPrefixRead
public import Green17.CountableSliceWeak

public section
open MeasureTheory Filter WithLp
open scoped BigOperators Topology BoundedContinuousFunction
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct

variable {J : Type*} [Fintype J]
variable {m : ℕ}

@[expose] noncomputable def physicalPrefixWeakTest
    (role : J → Fin 3) (β : J → ℝ) (t : ℝ) (a : Fin m → ternaryPhaseSupport) :
    EuclideanSpace ℝ (J × (Fin m → Fin 3)) →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun z => smoothPhase t
      (∑ j, β j * ∑ h, physicalRawHeadMode a (role j) h * z (j,h)),
      by unfold smoothPhase; fun_prop⟩ 2 (fun x y => by
        rw [dist_eq_norm]
        refine (norm_sub_le _ _).trans ?_
        norm_num [smoothPhase_norm])

variable (N : ℕ → ℕ)
variable (c : ℕ → ∀ i, (Fin (N i) → Fin 3) → ℝ)
variable (H : ∀ m, ℕ → Fin m → Fin 3) (d : ℕ → ℕ)

set_option maxHeartbeats 1000000 in
/-- Fixed-prefix weak convergence for the actual mixed empirical role
polynomials. The finite ternary prefix is independent of all Gaussian tail
coefficients. The countable coefficient model supplies every finite test. -/
theorem physicalPrefix_integral_tendsto [DecidableEq J]
    (U : Ultrafilter ℕ) (hGrow : ∀ᶠ i in (U : Filter ℕ), m ≤ N i)
    (hd : ∀ r i w, d r < siteModeDegree w → c r i w = 0)
    (R : ℕ → ℝ) (hR0 : ∀ r, 0 ≤ R r)
    (hR : ∀ r i, (∑ w, (c r i w)^2) ≤ (R r)^2)
    (q : ℕ → ℕ × ℕ × Fin 3) (ν : ProbabilityMeasure (ℕ → ℝ))
    (Z : ℕ → ((ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ))
    (hZ : ∀ (s : Finset ℕ) (γ : ℕ → ℝ),
      Tendsto (fun i => ∫ x, smoothPhase 1
          ((∑ r ∈ s, γ r • complementPhysicalRole N (physicalComplementSliceL2 N c H d)
            (q r).1 (q r).2.1 (q r).2.2 i) x) ∂std (FullAtomSpace N i)) (U : Filter ℕ)
        (𝓝 (∫ x, smoothPhase 1 ((∑ r ∈ s, γ r • Z r) x) ∂(ν : Measure (ℕ → ℝ)))))
    (e : (J × (Fin m → Fin 3)) ↪ ℕ) (r : J → (Fin m → Fin 3) → ℕ)
    (base : J → ℕ) (role : J → Fin 3) (β : J → ℝ) (t : ℝ)
    (he : ∀ j h, q (e (j,h)) = (m,r j h,role j))
    (hc : ∀ j h i, c (r j h) i = c (base j) i) (hh : ∀ j h, H m (r j h) = h) :
    let μ := Measure.pi (fun _ : Fin m => (ternaryPhaseProbability : Measure ternaryPhaseSupport))
    Tendsto (fun i => ∫ a, ∫ x, smoothPhase t
      (∑ j, β j * physicalTernaryPrefixPolynomial N a (role j) (c (base j) i) x)
      ∂std (FullAtomSpace N i) ∂μ) (U : Filter ℕ)
      (𝓝 (∫ a, ∫ x, physicalPrefixWeakTest role β t a
        (lpVectorRead (ν : Measure (ℕ → ℝ)) (fun j => Z (e j)) x)
        ∂(ν : Measure (ℕ → ℝ)) ∂μ)) := by
  classical
  let μ := Measure.pi (fun _ : Fin m => (ternaryPhaseProbability : Measure ternaryPhaseSupport))
  let τ (i : ℕ) : ProbabilityMeasure (FullAtomSpace N i → ℝ) := ⟨std _, by unfold std; infer_instance⟩
  let g i v := complementPhysicalRole N (physicalComplementSliceL2 N c H d)
    (q v).1 (q v).2.1 (q v).2.2 i
  have hg (i v : ℕ) : ‖g i v‖ ≤ R (q v).2.1 := by
    unfold g complementPhysicalRole
    rw [LinearIsometry.norm_map, LinearIsometry.norm_map]
    exact physicalComplementSliceL2_bound N c H d R hR0 hR _ _ _
  have hW := countableSlice_finiteRaw_integral_tendsto (U : Filter ℕ) τ ν g Z e
    (fun v => R (q v).2.1) hg hZ μ (physicalPrefixWeakTest role β t)
  apply hW.congr'
  filter_upwards [hGrow] with i hi
  apply integral_congr_ae
  filter_upwards [] with a
  apply integral_congr_ae
  have hp := ae_all_iff.2 (fun j : J => physicalTernaryPrefixPolynomial_ae N hi c H d hd
    (base j) (r j) (fun h => hc j h i) (hh j) a (role j))
  filter_upwards [hp] with x hx
  change smoothPhase t
    (∑ j, β j * ∑ h, physicalRawHeadMode a (role j) h * g i (e (j,h)) x) = _
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [hx j]
  congr 1
  apply Finset.sum_congr rfl
  intro h _
  unfold g
  rw [he j h]

#print axioms physicalPrefix_integral_tendsto
end Green17.PhaseHaar
