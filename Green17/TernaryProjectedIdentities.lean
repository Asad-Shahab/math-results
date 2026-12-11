module
public import Green17.TernaryProjectedCatalogue

public section
open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable {K : Type} [Encodable K]
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
variable (D : K → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
variable (v : ∀ d, ℕ → GradeLimit (fun i => S i × Fin 2) U d) (m : ℕ → ℕ → ℕ)
variable (R : RoleProjectionData S U D A v m)

include hU in
theorem RoleProjectedCatalogue_split_ae_at
    (hD : ∀ k, 0 < D k)
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : RoleProjectedMarginals S U D A v m R ν)
    (n : ℕ) (k : K) (j : Fin 3) :
    ∀ᵐ x ∂(ν : Measure (ℕ → ℝ)),
      x (ternaryMixedRoleLabel (RoleProjectedLabel.base S U D A v m R k) j) =
        (∑ i : Fin (R.size n (D k)), R.coeff n k i *
          x (ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A v m R n ⟨⟨D k,hD k⟩,i⟩) j)) +
        x (ternaryMixedRoleLabel (RoleProjectedLabel.pend S U D A v m R n k) j) := by
  classical
  let J := Unit ⊕ (Fin (R.size n (D k)) ⊕ Unit)
  let f : J → RoleProjectedLabel S U D A v m R :=
    Sum.elim (fun _ => RoleProjectedLabel.base S U D A v m R k)
      (Sum.elim (fun i => RoleProjectedLabel.head S U D A v m R n ⟨⟨D k,hD k⟩,i⟩)
        (fun _ => RoleProjectedLabel.pend S U D A v m R n k))
  let c : J → ℝ := Sum.elim (fun _ => 1) (Sum.elim (fun i => -R.coeff n k i) (fun _ => -1))
  let G := RoleProjectedLabel.degree S U D A v m R
  let B := RoleProjectedLabel.family S U D A v m R
  have hf (a : J) : G (f a) = D k := by rcases a with a | a | a <;> rfl
  have hz : ∑ i, c i • gradeClass _ U (D k)
      (transportGradeFamilies (fun n => S n × Fin 2) (hf i) (B (f i))) = 0 := by
    change (∑ i : J, _) = _
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Fintype.sum_unique, c, Sum.elim_inl, one_smul]
    change gradeClass _ U (D k) (A k) +
      ((∑ i : Fin (R.size n (D k)), (-R.coeff n k i) •
        gradeClass _ U (D k) (R.head n (D k) i)) + (-1 : ℝ) • gradeClass _ U (D k) (R.pend n k)) = 0
    simp only [neg_smul, Finset.sum_neg_distrib, neg_one_smul]
    rw [R.split n k]
    simp only [one_smul, neg_one_smul]
    abel
  have he := ternaryMixedRole_linearIdentity_ae S U hU G B ν hν j (D k) f hf c hz
  filter_upwards [he] with x hx
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hx
  simp only [J,f,c,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,one_mul,neg_mul,
    Finset.sum_neg_distrib] at hx
  linarith

include hU in
/-- A single event of full measure realizes every scale's splitting identity
for every original primitive label and all three roles. -/
theorem RoleProjectedCatalogue_split_ae
    (hD : ∀ k, 0 < D k)
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : RoleProjectedMarginals S U D A v m R ν) :
    ∀ᵐ x ∂(ν : Measure (ℕ → ℝ)), ∀ n k j,
      x (ternaryMixedRoleLabel (RoleProjectedLabel.base S U D A v m R k) j) =
        (∑ i : Fin (R.size n (D k)), R.coeff n k i *
          x (ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A v m R n ⟨⟨D k,hD k⟩,i⟩) j)) +
        x (ternaryMixedRoleLabel (RoleProjectedLabel.pend S U D A v m R n k) j) := by
  simp only [ae_all_iff]
  exact RoleProjectedCatalogue_split_ae_at S U hU D A v m R hD ν hν

#print axioms RoleProjectedCatalogue_split_ae
end Green17.PhaseHaar
