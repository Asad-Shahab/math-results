module
public import Green17.TernaryPrimitivePrefixSplit
public import Green17.PrimitiveCoordinateIndependence
public import Green17.GaussianPrefixIndependence

public section
open Filter MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory InnerProductSpace Matrix.Norms.L2Operator
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
variable (d : ℕ)

theorem ternaryRoleImage_primitive (j : Fin 3)
    (A : GradeFamilies (fun i => S i × Fin 2) d)
    (h : gradeClass _ U d A ∈ rolePrimitiveSpace S U d) :
    gradeClass _ U d (ternaryRoleImage S j A) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators _ U d))ᗮ := by
  exact roleTensorFamilies_primitive _ _ U (fun i => ternaryRoleSite (S i) j)
    zero_le_one (fun i => roleMatrix_opNorm_le_one _ (ternaryRoleSite_isometry (S := S i) j))
    zero_le_one (fun i => roleMatrix_transpose_opNorm_le_one _ (ternaryRoleSite_isometry (S := S i) j)) A h

include hU in
/-- One actual Gaussian law carries the three prefix roles and the three tail
roles at a fixed positive grade. The full joint prefix is independent of the
full joint tail, not only of the corresponding role. -/
theorem ternaryRoleSplit_joint_independence (hd : 0 < d)
    (v : ℕ → GradeLimit (fun i => S i × Fin 2) U d) (m : ℕ)
    (P T : ℕ → GradeFamilies (fun i => S i × Fin 2) d)
    (hP : ∀ n, gradeClass _ U d (P n) ∈ ternaryRolePrefix S U d v m)
    (hT : ∀ n, gradeClass _ U d (T n) ∈ (ternaryRolePrefix S U d v m)ᗮ)
    (pP : ∀ n, gradeClass _ U d (P n) ∈ rolePrimitiveSpace S U d)
    (pT : ∀ n, gradeClass _ U d (T n) ∈ rolePrimitiveSpace S U d) :
    ∃ (ν : ProbabilityMeasure (ℕ → ℝ))
      (B : ℕ → GradeFamilies (fun i => S i × ternaryPhaseSupport) d)
      (pf tf : (ℕ × Fin 3) → ℕ),
      AmbientMarginals (fun i => S i × ternaryPhaseSupport) U (fun _ => d) B ν ∧
      (∀ z, B (pf z) = ternaryRoleImage S z.2 (P z.1)) ∧
      (∀ z, B (tf z) = ternaryRoleImage S z.2 (T z.1)) ∧
      IndepFun (fun (x : ℕ → ℝ) z => x (pf z)) (fun (x : ℕ → ℝ) z => x (tf z))
        (ν : Measure (ℕ → ℝ)) := by
  classical
  let β (i : ℕ) := S i × ternaryPhaseSupport
  let K := (ℕ × Fin 3) ⊕ (ℕ × Fin 3)
  let code : K → ℕ := Encodable.encode
  let W : K → GradeFamilies β d :=
    Sum.elim (fun z => ternaryRoleImage S z.2 (P z.1))
      (fun z => ternaryRoleImage S z.2 (T z.1))
  let B (n : ℕ) : GradeFamilies β d := (Function.partialInv code n).elim 0 W
  let pf (z : ℕ × Fin 3) := code (.inl z)
  let tf (z : ℕ × Fin 3) := code (.inr z)
  have hcode (k : K) : B (code k) = W k := by
    unfold B
    rw [Function.partialInv_left (f := code) Encodable.encode_injective]
    rfl
  have hpf (z : ℕ × Fin 3) : B (pf z) = ternaryRoleImage S z.2 (P z.1) := hcode (.inl z)
  have htf (z : ℕ × Fin 3) : B (tf z) = ternaryRoleImage S z.2 (T z.1) := hcode (.inr z)
  have hB (n : ℕ) : gradeClass β U d (B n) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators β U d))ᗮ := by
    unfold B
    cases Function.partialInv code n with
    | none =>
      change HilbertUltra.familyClassLinear (fun i => symmetricGrade (ι := β i) d) U 0 ∈ _
      rw [map_zero]
      exact Submodule.zero_mem _
    | some k =>
      cases k with
      | inl z => exact ternaryRoleImage_primitive S U d z.2 (P z.1) (pP z.1)
      | inr z => exact ternaryRoleImage_primitive S U d z.2 (T z.1) (pT z.1)
  obtain ⟨ν,_,hν⟩ := exists_countable_primitive_model β U (fun _ : ℕ => d) (fun _ => hd) B hB
  refine ⟨ν,B,pf,tf,hν,hpf,htf,?_⟩
  let C := primitiveListCovariance β U (fun _ => d) B
  have hps (g : Bool → ℕ) : (Matrix.of (fun a b => C (g a) (g b))).PosSemidef :=
    primitive_covariance_posSemidef β U (fun _ : Bool => d) (B ∘ g)
  refine gaussianCoordinateLaws_indep_prefix_tail ν C
    (primitiveCoordinateLaws β U _ B ν hν) hps pf tf (fun p t => ?_)
  change primitivePairCovariance β U (B (pf p)) (B (tf t)) = 0
  rw [hpf,htf]
  exact (ternaryRolePrefix_crossCovariance_zero S U hU d v m p.2 t.2 (P p.1) (T t.1)
    (hP p.1) (hT t.1)).1

#print axioms ternaryRoleSplit_joint_independence
end Green17.PhaseHaar
