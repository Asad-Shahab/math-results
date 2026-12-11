module
public import Green17.TernaryMixedRoleModel

public section
open MeasureTheory Filter ProbabilityTheory
open scoped Topology InnerProductSpace ProbabilityTheory
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
variable (v : ∀ d, ℕ → GradeLimit (fun i => S i × Fin 2) U d) (m : ℕ → ℕ)

include hU
theorem ternaryRolePrefix_crossCovariance_mixed_zero (d e : ℕ) (j l : Fin 3)
    (a : GradeFamilies (fun i => S i × Fin 2) d) (b : GradeFamilies (fun i => S i × Fin 2) e)
    (ha : gradeClass _ U d a ∈ ternaryRolePrefix S U d (v d) (m d))
    (hb : gradeClass _ U e b ∈ (ternaryRolePrefix S U e (v e) (m e))ᗮ) :
    primitivePairCovariance _ U (ternaryRoleImage S j a) (ternaryRoleImage S l b) = 0 := by
  by_cases h : e=d
  · subst e
    exact (ternaryRolePrefix_crossCovariance_zero S U hU d (v d) (m d) j l a b ha hb).1
  · simp only [primitivePairCovariance,dite_eq_right h]

variable {K : Type} [Encodable K] (D : K → ℕ)
  (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))

/-- In one mixed-grade Gaussian catalogue containing all the original inputs
and all designated splits, the entire joint prefix is independent of the
entire joint tail. This holds for any m without changing the ambient law. -/
theorem ternaryMixedRole_split_independent {P T : Type}
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : TernaryMixedRoleMarginals S U D A ν)
    (p : P → K) (t : T → K)
    (hp : ∀ i, gradeClass _ U (D (p i)) (A (p i)) ∈
      ternaryRolePrefix S U (D (p i)) (v (D (p i))) (m (D (p i))))
    (ht : ∀ i, gradeClass _ U (D (t i)) (A (t i)) ∈
      (ternaryRolePrefix S U (D (t i)) (v (D (t i))) (m (D (t i))))ᗮ) :
    IndepFun (fun (x : ℕ → ℝ) (z : P × Fin 3) => x (ternaryMixedRoleLabel (p z.1) z.2))
      (fun (x : ℕ → ℝ) (z : T × Fin 3) => x (ternaryMixedRoleLabel (t z.1) z.2))
      (ν : Measure (ℕ → ℝ)) := by
  let β (i : ℕ) := S i × ternaryPhaseSupport
  let E := ternaryMixedRoleDegree D
  let B := ternaryMixedRoleCatalogue S D A
  let C := primitiveListCovariance β U E B
  have hps (g : Bool → ℕ) : (Matrix.of (fun a b => C (g a) (g b))).PosSemidef :=
    primitive_covariance_posSemidef β U (E ∘ g) (fun z => B (g z))
  refine gaussianCoordinateLaws_indep_prefix_tail ν C (primitiveCoordinateLaws β U E B ν hν) hps
    (fun z : P × Fin 3 => ternaryMixedRoleLabel (p z.1) z.2)
    (fun z : T × Fin 3 => ternaryMixedRoleLabel (t z.1) z.2) (fun a b => ?_)
  change primitiveListCovariance β U E B _ _ = 0
  rw [ternaryMixedRole_covariance_label S U D A]
  exact ternaryRolePrefix_crossCovariance_mixed_zero S U hU v m _ _ a.2 b.2
    (A (p a.1)) (A (t b.1)) (hp a.1) (ht b.1)

#print axioms ternaryMixedRole_split_independent
end Green17.PhaseHaar
