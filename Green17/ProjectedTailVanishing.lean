module
public import Green17.TernaryProjectedIdentities
public import Green17.FiniteProjectedWindow

public section
open Filter MeasureTheory
open scoped BigOperators InnerProductSpace
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable {K : Type}
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ)
variable (D : K → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
variable (v : ∀ d, ℕ → GradeLimit (fun i => S i × Fin 2) U d) (m : ℕ → ℕ → ℕ)
variable (R : RoleProjectionData S U D A v m)

/-- An original coordinate already in the window has zero projected tail. -/
theorem RoleProjectionData.pend_zero_of_mem (n : ℕ) (k : K)
    (h : gradeClass _ U (D k) (A k) ∈ ternaryRolePrefix S U (D k) (v (D k)) (m n (D k))) :
    gradeClass _ U (D k) (R.pend n k) = 0 := by
  let P := ternaryRolePrefix S U (D k) (v (D k)) (m n (D k))
  let b := ∑ j : Fin (R.size n (D k)), R.coeff n k j • gradeClass _ U (D k) (R.head n (D k) j)
  have hb : b ∈ P := Submodule.sum_mem _ (fun i _ => P.smul_mem _ (R.head_mem n (D k) i))
  have he : gradeClass _ U (D k) (A k) - b = gradeClass _ U (D k) (R.pend n k) := by
    change gradeClass _ U (D k) (A k) - (∑ j : Fin (R.size n (D k)), R.coeff n k j • gradeClass _ U (D k) (R.head n (D k) j)) = _
    rw [R.split n k]
    abel
  have ht : gradeClass _ U (D k) (R.pend n k) ∈ P ⊓ Pᗮ :=
    ⟨he ▸ P.sub_mem h hb, R.pend_mem n k⟩
  rwa [P.inf_orthogonal_eq_bot, Submodule.mem_bot] at ht

variable [Encodable K]

theorem RoleProjectedCatalogue_pend_zero_ae (hU : (U : Filter ℕ) ≤ atTop)
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : RoleProjectedMarginals S U D A v m R ν)
    (n : ℕ) (k : K) (j : Fin 3)
    (h : gradeClass _ U (D k) (A k) ∈ ternaryRolePrefix S U (D k) (v (D k)) (m n (D k))) :
    ∀ᵐ x ∂(ν : Measure (ℕ → ℝ)),
      x (ternaryMixedRoleLabel (RoleProjectedLabel.pend S U D A v m R n k) j) = 0 := by
  have hz := RoleProjectionData.pend_zero_of_mem S U D A v m R n k h
  let G := RoleProjectedLabel.degree S U D A v m R
  let B := RoleProjectedLabel.family S U D A v m R
  let f (_ : Unit) := RoleProjectedLabel.pend S U D A v m R n k
  have hzero : ∑ a : Unit, (1 : ℝ) • gradeClass _ U (D k)
      (transportGradeFamilies (fun i => S i × Fin 2) (show G (f a) = D k from rfl) (B (f a))) = 0 := by
    simp only [Fintype.sum_unique,one_smul]
    change gradeClass _ U (D k) (R.pend n k) = 0
    exact hz
  have hl := ternaryMixedRole_linearIdentity_ae S U hU G B ν hν j (D k) f (fun _ => rfl)
    (fun _ => 1) hzero
  simpa only [Fintype.sum_unique,one_mul] using hl

#print axioms RoleProjectedCatalogue_pend_zero_ae
#print axioms RoleProjectionData.pend_zero_of_mem
end Green17.PhaseHaar
