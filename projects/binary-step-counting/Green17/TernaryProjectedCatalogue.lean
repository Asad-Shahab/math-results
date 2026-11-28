module
public import Green17.RoleProjectionData
public import Green17.TernaryMixedPrefixIndependence

public section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology InnerProductSpace ProbabilityTheory
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable {K : Type} [Encodable K]
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
variable (D : K → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
variable (v : ∀ d, ℕ → GradeLimit (fun i => S i × Fin 2) U d) (m : ℕ → ℕ → ℕ)
variable (R : RoleProjectionData S U D A v m)

abbrev PositiveDegree := {d : ℕ // 0 < d}

abbrev RoleProjectedHead (n : ℕ) := Σ d : PositiveDegree, Fin (R.size n d.val)

abbrev RoleProjectedLabel :=
  K ⊕ ((Σ n : ℕ, RoleProjectedHead S U D A v m R n) ⊕ (ℕ × K))

@[expose] def RoleProjectedLabel.base (k : K) :
    RoleProjectedLabel S U D A v m R := .inl k

@[expose] def RoleProjectedLabel.head (n : ℕ) (k : RoleProjectedHead S U D A v m R n) :
    RoleProjectedLabel S U D A v m R := .inr (.inl ⟨n,k⟩)

@[expose] def RoleProjectedLabel.pend (n : ℕ) (k : K) :
    RoleProjectedLabel S U D A v m R := .inr (.inr (n,k))

@[expose] def RoleProjectedLabel.degree : RoleProjectedLabel S U D A v m R → ℕ
  | .inl k => D k
  | .inr (.inl k) => k.2.1.val
  | .inr (.inr k) => D k.2

@[expose] noncomputable def RoleProjectedLabel.family :
    ∀ k : RoleProjectedLabel S U D A v m R, GradeFamilies (fun i => S i × Fin 2)
      (RoleProjectedLabel.degree S U D A v m R k)
  | .inl k => A k
  | .inr (.inl ⟨n, ⟨d,j⟩⟩) => R.head n d.val j
  | .inr (.inr (n,k)) => R.pend n k

theorem RoleProjectedLabel.degree_pos (hD : ∀ k, 0 < D k)
    (k : RoleProjectedLabel S U D A v m R) :
    0 < RoleProjectedLabel.degree S U D A v m R k := by
  rcases k with k | ⟨n,⟨d,k⟩⟩ | ⟨n,k⟩
  · exact hD k
  · exact d.property
  · exact hD k

theorem RoleProjectedLabel.family_primitive
    (hA : ∀ k, gradeClass _ U (D k) (A k) ∈ rolePrimitiveSpace S U (D k))
    (k : RoleProjectedLabel S U D A v m R) :
    gradeClass _ U _ (RoleProjectedLabel.family S U D A v m R k) ∈
      rolePrimitiveSpace S U (RoleProjectedLabel.degree S U D A v m R k) := by
  rcases k with k | ⟨n,⟨d,k⟩⟩ | ⟨n,k⟩
  · exact hA k
  · exact R.head_primitive n d.val k
  · exact R.pend_primitive n k

noncomputable abbrev RoleProjectedMarginals (ν : ProbabilityMeasure (ℕ → ℝ)) :=
  TernaryMixedRoleMarginals S U (RoleProjectedLabel.degree S U D A v m R)
    (RoleProjectedLabel.family S U D A v m R) ν

/-- All original, head, and projected tail labels at every chosen scale and
grade are enrolled in the same law. -/
theorem exists_ternaryProjectedCatalogue_model
    (hD : ∀ k, 0 < D k)
    (hA : ∀ k, gradeClass _ U (D k) (A k) ∈ rolePrimitiveSpace S U (D k)) :
    ∃ ν : ProbabilityMeasure (ℕ → ℝ), RoleProjectedMarginals S U D A v m R ν := by
  obtain ⟨ν,_,hν⟩ := exists_ternaryMixedRole_model S U
    (RoleProjectedLabel.degree S U D A v m R) (RoleProjectedLabel.family S U D A v m R)
    (RoleProjectedLabel.degree_pos S U D A v m R hD)
    (RoleProjectedLabel.family_primitive S U D A v m R hA)
  exact ⟨ν,hν⟩

include hU in
theorem RoleProjectedCatalogue_independent (ν : ProbabilityMeasure (ℕ → ℝ))
    (hν : RoleProjectedMarginals S U D A v m R ν) (n : ℕ) :
    IndepFun
      (fun (x : ℕ → ℝ) (z : RoleProjectedHead S U D A v m R n × Fin 3) =>
        x (ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A v m R n z.1) z.2))
      (fun (x : ℕ → ℝ) (z : K × Fin 3) =>
        x (ternaryMixedRoleLabel (RoleProjectedLabel.pend S U D A v m R n z.1) z.2))
      (ν : Measure (ℕ → ℝ)) :=
  ternaryMixedRole_split_independent S U hU v (m n)
    (RoleProjectedLabel.degree S U D A v m R)
    (RoleProjectedLabel.family S U D A v m R)
    ν hν (RoleProjectedLabel.head S U D A v m R n) (RoleProjectedLabel.pend S U D A v m R n)
    (fun ⟨d,j⟩ => R.head_mem n d.val j) (R.pend_mem n)

#print axioms exists_ternaryProjectedCatalogue_model
#print axioms RoleProjectedCatalogue_independent
end Green17.PhaseHaar
