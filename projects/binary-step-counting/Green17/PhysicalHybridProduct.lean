module
public import Green17.FiniteGroupProductLaw
public import Green17.PhysicalRawGaussianLaw

public section
open Filter MeasureTheory ProbabilityTheory WithLp
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.PrefixHitting

variable {K : Type} [Encodable K] (m : ℕ)
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (s : ∀ i, Fin m → S i)
variable (D : K → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))

@[expose] noncomputable def physicalHybridRawRead (r : Fin m) (x : ℕ → ℝ) :
    EuclideanSpace ℝ (Fin 2 × Fin 3) :=
  toLp 2 (fun j => x (ternaryMixedRoleLabel (Sum.inl (r,j.1) : PhysicalHybridLabel (K := K) m) j.2))

@[expose] def physicalHybridTailRead (x : ℕ → ℝ) (j : K × Fin 3) : ℝ :=
  x (ternaryMixedRoleLabel (Sum.inr j.1 : PhysicalHybridLabel (K := K) m) j.2)

theorem measurable_physicalHybridRawRead (r : Fin m) :
    Measurable (physicalHybridRawRead (K := K) m r) :=
  ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_apply _)).measurable

theorem measurable_physicalHybridTailRead :
    Measurable (physicalHybridTailRead (K := K) m) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

/-- The true joint Gaussian limit of a raw head and complement coordinates
is exactly the finite product of matching Gaussian raw blocks, times the
unmodified joint tail law. -/
theorem physicalHybridCatalogue_productLaw (ν : ProbabilityMeasure (ℕ → ℝ))
    (hν : PhysicalHybridMarginals m S U s D A ν) (hD : ∀ k, 0 < D k)
    (Q : ∀ i, Set (S i))
    (hs : ∀ᶠ i in (U : Filter ℕ), Function.Injective (s i) ∧ ∀ a, s i a ∉ Q i)
    (hQ : ∀ k, ∀ᶠ i in (U : Filter ℕ), gradeSiteSupported (Q i) ((A k).val i)) :
    ((ν : Measure (ℕ → ℝ)).map (fun x => ((fun r => physicalHybridRawRead (K := K) m r x),
      physicalHybridTailRead (K := K) m x))) =
      (Measure.pi (fun _ : Fin m =>
        (stdGaussian (EuclideanSpace ℝ ternaryPhaseSupport)).map
          (Green17.matrixEuclideanMap rawGaussianObservationMatrix))).prod
        ((ν : Measure (ℕ → ℝ)).map (physicalHybridTailRead (K := K) m)) := by
  let X := physicalHybridRawRead (K := K) m
  let Y := physicalHybridTailRead (K := K) m
  let Gp (i : PhysicalHybridGroup m) := physicalHybridGroupIndex (K := K) m i × Fin 3 → ℝ
  let H (i : PhysicalHybridGroup m) := FiniteGroupType (EuclideanSpace ℝ (Fin 2 × Fin 3)) (K × Fin 3 → ℝ) i
  let read (i : PhysicalHybridGroup m) (x : ℕ → ℝ) (j : physicalHybridGroupIndex (K := K) m i × Fin 3) :=
    x (ternaryMixedRoleLabel (physicalHybridGroupLabel m i j.1) j.2)
  let q : ∀ i : PhysicalHybridGroup m, Gp i → H i := fun i => match i with
    | .inl _ => toLp 2
    | .inr _ => id
  have hq (i : PhysicalHybridGroup m) : Measurable (q i) := by
    rcases i with _ | _
    · change Measurable (toLp 2 : (Fin 2 × Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 2 × Fin 3))
      exact (PiLp.continuous_toLp 2 _).measurable
    · exact measurable_id
  have hind := physicalHybridCatalogue_independent m S U s D A ν hν hD Q hs hQ
  have hi : iIndepFun (finiteGroupRead X Y) (ν : Measure (ℕ → ℝ)) := by
    have hc := hind.comp q hq
    have he : (fun i => q i ∘ read i) = finiteGroupRead X Y := by
      funext i
      rcases i with _ | _ <;> rfl
    rw [← he]
    exact hc
  have h := finiteGroup_productLaw (ν : Measure (ℕ → ℝ)) X Y
    (measurable_physicalHybridRawRead (K := K) m) (measurable_physicalHybridTailRead (K := K) m) hi
  change (ν : Measure (ℕ → ℝ)).map (fun x => ((fun r => X r x),Y x)) = _
  rw [h]
  congr 1
  exact congrArg Measure.pi (funext (physicalHybridCatalogue_raw_blockLaw m S U s D A ν hν))

#print axioms physicalHybridCatalogue_productLaw
end Green17.PhaseHaar
