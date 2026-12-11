module
public import Green17.TernaryProjectedCatalogue
public import Green17.TernaryGaussianPrefixFloor

public section
open Filter MeasureTheory ProbabilityTheory Matrix
open scoped MatrixOrder
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable {K : Type} [Encodable K]
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ)
variable (D : K → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
variable (v : ∀ d, ℕ → GradeLimit (fun i => S i × Fin 2) U d) (m : ℕ → ℕ → ℕ)
variable (R : RoleProjectionData S U D A v m)

theorem RoleProjectedCatalogue_head_normal {J : Type} [DecidableEq J]
    (n : ℕ) (f : J ↪ RoleProjectedHead S U D A v m R n) (i j : J) :
    primitivePairCovariance _ U (R.head n (f i).1.val (f i).2)
      (R.head n (f j).1.val (f j).2) = if i = j then 1 else 0 := by
  classical
  rcases hi : f i with ⟨⟨di,hdi⟩,ki⟩
  rcases hj : f j with ⟨⟨dj,hdj⟩,kj⟩
  by_cases h : dj=di
  · subst dj
    have he : ki=kj ↔ i=j := by
      constructor
      · intro h'
        apply f.injective
        rw [hi,hj,h']
      · rintro rfl
        cases hi.symm.trans hj
        rfl
    simpa only [he] using R.head_normal n di ki kj
  · have hn : i ≠ j := by
      rintro rfl
      exact h (congrArg (fun q => q.1.val) (hj.symm.trans hi))
    change primitivePairCovariance _ U (R.head n di ki) (R.head n dj kj) = _
    simp only [primitivePairCovariance, dite_eq_right h, ite_eq_right hn]

theorem RoleProjectedCatalogue_finiteHeadFloor {J : Type} [Fintype J] [DecidableEq J]
    (n b : ℕ) (f : J ↪ RoleProjectedHead S U D A v m R n)
    (hb : ∀ j, (f j).1.val ≤ b) :
    (Matrix.of (fun i j : Fin 3 × J =>
      primitiveListCovariance (fun t => S t × ternaryPhaseSupport) U
        (ternaryMixedRoleDegree (RoleProjectedLabel.degree S U D A v m R))
        (ternaryMixedRoleCatalogue S (RoleProjectedLabel.degree S U D A v m R)
          (RoleProjectedLabel.family S U D A v m R))
        (ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A v m R n (f i.2)) i.1)
        (ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A v m R n (f j.2)) j.1)) -
      Green17.GaussianPrefix.commonCov ((1/2 : ℝ)^b)).PosSemidef := by
  classical
  let g (j : J) : Fin (b+1) := ⟨(f j).1.val, Nat.lt_succ_of_le (hb j)⟩
  let a (j : J) : GradeFamilies (fun i => S i × Fin 2) (g j).val :=
    R.head n (f j).1.val (f j).2
  have ha (i j : J) : primitivePairCovariance _ U (a i) (a j) = if i=j then 1 else 0 :=
    RoleProjectedCatalogue_head_normal S U D A v m R n f i j
  convert ternaryGaussianPrefix_commonCov_sub_posSemidef S U b g a ha using 1
  congr 1
  ext i j
  simp only [Matrix.of_apply, ternaryMixedRole_covariance_label]
  rfl

#print axioms RoleProjectedCatalogue_finiteHeadFloor
end Green17.PhaseHaar
