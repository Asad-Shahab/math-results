module
public import Green17.OriginalPrimitiveWindows

public section
open Filter MeasureTheory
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
/-- Represent any catalogue label already in a chosen window by the
window's normalized coordinates, on the very same Gaussian model. -/
theorem RoleProjectedCatalogue_ae_in_window
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : RoleProjectedMarginals S U D A v m R ν)
    (n : ℕ) (l : RoleProjectedLabel S U D A v m R) (j : Fin 3)
    (d : {d : ℕ // 0 < d}) (hd : RoleProjectedLabel.degree S U D A v m R l = d.val)
    (c : Fin (R.size n d.val) → ℝ)
    (hc : gradeClass _ U d.val
      (transportGradeFamilies (fun i => S i × Fin 2) hd (RoleProjectedLabel.family S U D A v m R l))
      = ∑ a, c a • gradeClass _ U d.val (R.head n d.val a)) :
    ∀ᵐ x ∂(ν : Measure (ℕ → ℝ)), x (ternaryMixedRoleLabel l j) =
      ∑ a, c a * x (ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A v m R n ⟨d,a⟩) j) := by
  classical
  let J := Unit ⊕ Fin (R.size n d.val)
  let f : J → RoleProjectedLabel S U D A v m R :=
    Sum.elim (fun _ => l) (fun a => RoleProjectedLabel.head S U D A v m R n ⟨d,a⟩)
  let b : J → ℝ := Sum.elim (fun _ => 1) (fun a => -c a)
  let D' := RoleProjectedLabel.degree S U D A v m R
  let B' := RoleProjectedLabel.family S U D A v m R
  have hf (a : J) : D' (f a) = d.val := by
    cases a
    · exact hd
    · rfl
  have hz : ∑ a, b a • gradeClass _ U d.val
      (transportGradeFamilies (fun i => S i × Fin 2) (hf a) (B' (f a))) = 0 := by
    change (∑ a : J, _) = _
    rw [Fintype.sum_sum_type]
    simp only [Fintype.sum_unique,b,Sum.elim_inl,one_smul]
    change gradeClass _ U d.val (transportGradeFamilies (fun i => S i × Fin 2) hd (B' l)) +
      (∑ a : Fin (R.size n d.val), (-c a) • gradeClass _ U d.val (R.head n d.val a)) = 0
    rw [hc]
    simp only [neg_smul,Finset.sum_neg_distrib,add_neg_cancel]
  have H := ternaryMixedRole_linearIdentity_ae S U hU D' B' ν hν j d.val f hf b hz
  filter_upwards [H] with x hx
  rw [Fintype.sum_sum_type] at hx
  simp only [Fintype.sum_unique,b,f,Sum.elim_inl,Sum.elim_inr,one_mul,neg_mul,Finset.sum_neg_distrib] at hx
  linarith

include hU in
/-- All earlier normalized coordinates are exactly linear functions of
later head coordinates on a single event of full measure. -/
theorem exists_nestedProjectedIdentities (hm : ∀ d, Monotone (m · d))
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : RoleProjectedMarginals S U D A v m R ν) :
    ∃ C : ∀ n l, n ≤ l → ∀ d : PositiveDegree, Fin (R.size n d.val) → Fin (R.size l d.val) → ℝ,
      ∀ᵐ x ∂(ν : Measure (ℕ → ℝ)), ∀ n l (h : n ≤ l) d a j,
        x (ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A v m R n ⟨d,a⟩) j) =
        ∑ b, C n l h d a b * x (ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A v m R l ⟨d,b⟩) j) := by
  classical
  have hC (n l : ℕ) (h : n ≤ l) (d : PositiveDegree) (a : Fin (R.size n d.val)) :=
    R.head_span l d.val _ ((ternaryRolePrefix_mono S U d.val (v d.val) (hm d.val h))
      (R.head_mem n d.val a))
  choose C hC using hC
  refine ⟨C,?_⟩
  have H (n l : ℕ) (d : PositiveDegree) (a : Fin (R.size n d.val)) (j : Fin 3) :
      ∀ᵐ x ∂(ν : Measure (ℕ → ℝ)), ∀ h : n ≤ l,
        x (ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A v m R n ⟨d,a⟩) j) =
        ∑ b, C n l h d a b * x (ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A v m R l ⟨d,b⟩) j) := by
    by_cases h : n ≤ l
    · have hh := RoleProjectedCatalogue_ae_in_window S U hU D A v m R ν hν l
        (RoleProjectedLabel.head S U D A v m R n ⟨d,a⟩) j d rfl (C n l h d a) (hC n l h d a)
      filter_upwards [hh] with x hx
      exact fun _ => hx
    · exact Filter.Eventually.of_forall fun _ h' => (h h').elim
  have H' : ∀ᵐ x ∂(ν : Measure (ℕ → ℝ)), ∀ n l d a j h,
      x (ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A v m R n ⟨d,a⟩) j) =
      ∑ b, C n l h d a b * x (ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A v m R l ⟨d,b⟩) j) := by
    simp only [ae_all_iff]
    intro n l d a j h
    exact (H n l d a j).mono (fun _ hx => hx h)
  exact H'.mono (fun _ hx n l h d a j => hx n l d a j h)

#print axioms exists_nestedProjectedIdentities
end Green17.PhaseHaar
