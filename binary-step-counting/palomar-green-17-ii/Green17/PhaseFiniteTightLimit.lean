module
public import Green17.PhaseTightApproximation

/-! Independent Haar phase law for any finite jointly tight collection with
bounded-degree approximants. -/
public section
open MeasureTheory Filter Set BoundedContinuousFunction
open scoped BigOperators Topology NNReal
namespace Green17.PhaseHaar

variable {G S J M : Type*} [AddCommGroup G] [Countable G] [Fintype J] {N : ℕ → ℕ}
variable (F : G →+ (S → ScalarPhaseArray N)) (D : Set (Fin 3 → S))
variable [Fintype D] [MeasurableSpace D] [MeasurableSingletonClass D]
variable (μ : Measure D) [IsProbabilityMeasure μ]

/-- A finite-mode approximation whose total influence is bounded along the
ultrafilter. The standard bound by degree times total squared norm suffices. -/
structure FeatureModes (U : Ultrafilter ℕ) (N : ℕ → ℕ) {X : Type*}
    [Fintype X] [MeasurableSpace X] (μ : Measure X) (J M : Type*) [Fintype J] where
  m : ℕ → J → Finset M
  f : (n : ℕ) → J → M → (Fin (N n) → X) → ℂ
  support : (n : ℕ) → J → M → Finset (Fin (N n))
  orth : ∀ n j b, b ∈ m n j → ∀ c, c ∈ m n j → b ≠ c →
    ∑ x : Fin (N n) → X, (coordinateProductWeight (fun _ d => μ.real {d}) x : ℂ) *
      (f n j b x * star (f n j c x)) = 0
  depends : ∀ n j b, b ∈ m n j → ∀ x y : Fin (N n) → X,
    (∀ i ∈ support n j b, x i = y i) → f n j b x = f n j b y
  bound : ℝ
  eventually_influence_le : ∀ᶠ n in (U : Filter ℕ), (∑ i, mixedCoordinateInfluence
    (fun _ d => μ.real {d}) (m n) (f n) (support n) i) ≤ bound

@[expose] noncomputable def FeatureModes.eval {U : Ultrafilter ℕ} {N : ℕ → ℕ} {X : Type*}
    [Fintype X] [MeasurableSpace X] {μ : Measure X} (M₀ : FeatureModes U N μ J M)
    (n : ℕ) (x : Fin (N n) → X) (j : J) : ℂ :=
  ∑ b ∈ M₀.m n j, M₀.f n j b x

/-- The Haar factor is independent of any finite collection of feature limits
with mean-distance approximations by low-degree mode families. -/
theorem empiricalPhaseFeatures_tight_independent
    (U : Ultrafilter ℕ) (K : AddSubgroup (ScalarPhaseArray N))
    (hK : ∀ a ∈ K, a ∈ boundedPhaseSubgroup N U → a = 0)
    (hF : ∀ g s, F g s ∈ K)
    (o : D) (ho : ∀ g j, F g (o.val j) = 0)
    (hμ : ∀ d : D, 0 < μ.real {d})
    (y : (n : ℕ) → (Fin (N n) → D) → (J → ℂ))
    (ξ : ProbabilityMeasure (phaseDual (phaseResonance F D) × (J → ℂ)))
    (hξ : Tendsto (empiricalPhaseFeatures F D μ y) (U : Filter ℕ) (𝓝 ξ))
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ A : FeatureModes U N μ J M,
      ∀ᶠ n in (U : Filter ℕ),
        (∫ x : Fin (N n) → D, dist (y n x) (A.eval n x) ∂(Measure.pi fun _ => μ)) < ε) :
    ξ.val = (phaseHaar (phaseResonance F D)).prod (ξ.val.map Prod.snd) := by
  apply phaseMixed_lipschitz_limit_independent (phaseResonance F D) _ ξ hξ
  intro a ha g hg
  obtain ⟨L,hL⟩ := hg
  apply mixed_zero_of_approximation F D μ g L hL y a
  intro ε hε
  obtain ⟨A,hA⟩ := happrox ε hε
  refine ⟨A.eval,hA,?_⟩
  exact empiricalPhaseFeatures_finite_mixed_zero F D μ U K hK hF o ho hμ
    A.m A.f A.support A.orth A.depends A.bound A.eventually_influence_le a ha g L hL

#print axioms empiricalPhaseFeatures_tight_independent
end Green17.PhaseHaar
