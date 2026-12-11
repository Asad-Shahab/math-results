module
public import Green17.NestedProjectedIdentity
public import Green17.CompatibleHeadPaths

public section
open MeasureTheory Filter
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.PrefixHitting

variable {K : Type} [Encodable K]
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ)
variable (D : K → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
variable (v : ∀ d, ℕ → GradeLimit (fun i => S i × Fin 2) U d) (m : ℕ → ℕ → ℕ)
variable (R : RoleProjectionData S U D A v m)

abbrev GaussianHeadCoefficients := ∀ n l, n ≤ l → ∀ d : PositiveDegree,
  Fin (R.size n d.val) → Fin (R.size l d.val) → ℝ

@[expose] noncomputable def gaussianHeadTransition (C : GaussianHeadCoefficients S U D A v m R)
    (n l : ℕ) (h : n ≤ l) (z : RoleProjectedHead S U D A v m R l → ℝ)
    (k : RoleProjectedHead S U D A v m R n) : ℝ :=
  ∑ b, C n l h k.1 k.2 b * z ⟨k.1,b⟩

theorem measurable_gaussianHeadTransition (C : GaussianHeadCoefficients S U D A v m R)
    (n l : ℕ) (h : n ≤ l) : Measurable (gaussianHeadTransition S U D A v m R C n l h) := by
  apply Measurable.of_eval
  intro k
  exact Finset.measurable_sum _ fun b _ => measurable_const.mul (measurable_pi_apply (⟨k.1,b⟩ : RoleProjectedHead S U D A v m R l))

@[expose] def gaussianHeadPath (j : Fin 3) (x : ℕ → ℝ) (n : ℕ)
    (k : RoleProjectedHead S U D A v m R n) : ℝ :=
  x (ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A v m R n k) j)

theorem measurable_gaussianHeadPath (j : Fin 3) : Measurable (gaussianHeadPath S U D A v m R j) :=
  Measurable.of_eval fun n => Measurable.of_eval fun k => measurable_pi_apply _

/-- An actual three-role Gaussian model lies on the compatible projective
path space, simultaneously for every role. -/
theorem exists_gaussianHeadPath_compatible (hU : (U : Filter ℕ) ≤ atTop)
    (hm : ∀ d, Monotone (m · d)) (ν : ProbabilityMeasure (ℕ → ℝ))
    (hν : RoleProjectedMarginals S U D A v m R ν) :
    ∃ C : GaussianHeadCoefficients S U D A v m R,
      ∀ᵐ x ∂(ν : Measure (ℕ → ℝ)), ∀ j,
        gaussianHeadPath S U D A v m R j x ∈ compatibleHeadPaths (gaussianHeadTransition S U D A v m R C) := by
  obtain ⟨C,hC⟩ := exists_nestedProjectedIdentities S U hU D A v m R hm ν hν
  refine ⟨C,hC.mono ?_⟩
  intro x hx j n l h
  funext k
  exact (hx n l h k.1 k.2 j).symm

variable (C : GaussianHeadCoefficients S U D A v m R)

abbrev GaussianCompatibleHeadPath := compatibleHeadPaths (gaussianHeadTransition S U D A v m R C)

noncomputable def gaussianCompatibleHeadFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace (GaussianCompatibleHeadPath S U D A v m R C)) :=
  compatibleHeadFiltration _ (measurable_gaussianHeadTransition S U D A v m R C)

theorem gaussianCompatibleHeadFiltration_exhausts :
    (⨆ n, gaussianCompatibleHeadFiltration S U D A v m R C n) =
      (inferInstance : MeasurableSpace (GaussianCompatibleHeadPath S U D A v m R C)) :=
  compatibleHeadFiltration_exhausts _ _

#print axioms exists_gaussianHeadPath_compatible
#print axioms gaussianCompatibleHeadFiltration_exhausts
end Green17.PhaseHaar
