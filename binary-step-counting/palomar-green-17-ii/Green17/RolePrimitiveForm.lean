module
public import Green17.RoleGaussianPullback

public section
open Filter Matrix WithLp MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace BigOperators
namespace Green17.SymmetricChaos
open HermiteProduct

variable (U : Ultrafilter ℕ) (α β : ℕ → Type*)
  [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]

/-- Transport the primitive leaves of a finite form into a common ambient
space, without changing any of its label choices or coefficients. -/
@[expose] noncomputable def PrimitiveFiniteForm.roleMap (F : PrimitiveFiniteForm U α)
    (M : ∀ i, Matrix (β i) (α i) ℝ) {C D : ℝ}
    (hC : 0 ≤ C) (hM : ∀ i, ‖M i‖ ≤ C) (hD : 0 ≤ D) (hMT : ∀ i, ‖(M i)ᵀ‖ ≤ D) :
    PrimitiveFiniteForm U β where
  J := F.J
  D := F.D
  pos := F.pos
  B := fun j => roleTensorFamilies α β M hC hM (F.B j)
  primitive := fun j => roleTensorFamilies_primitive α β U M hC hM hD hMT (F.B j) (F.primitive j)
  terms := F.terms

theorem PrimitiveFiniteForm.roleMap_physical (F : PrimitiveFiniteForm U α)
    (M : ∀ i, Matrix (β i) (α i) ℝ) {C D : ℝ}
    (hC : 0 ≤ C) (hM : ∀ i, ‖M i‖ ≤ C) (hD : 0 ≤ D) (hMT : ∀ i, ‖(M i)ᵀ‖ ≤ D)
    (hiso : ∀ i, (M i)ᵀ * M i = 1) (i : ℕ) :
    (F.roleMap U α β M hC hM hD hMT).physical U β i =
      roleGaussianPullback (M i) (hiso i) (F.physical U α i) := by
  unfold PrimitiveFiniteForm.roleMap PrimitiveFiniteForm.physical
  let X (j : F.J) := ((F.B j).val i).val.ofLp
  change canonicalWickLinear β F.D (fun j => roleTensorFamilies α β M hC hM (F.B j)) i F.terms =
    roleGaussianPullback (M i) (hiso i) (canonicalWickLinear α F.D F.B i F.terms)
  generalize F.terms = L
  induction L with
  | nil => rw [canonicalWickLinear,canonicalWickLinear,map_zero]
  | cons a L ih =>
    obtain ⟨c,W⟩ := a
    simp only [canonicalWickLinear,map_add,map_smul,← ih,roleGaussianPullback_canonicalWick]
    rfl

theorem rolePullback_uniformlyGraded
    (M : ∀ i, Matrix (β i) (α i) ℝ) (hiso : ∀ i, (M i)ᵀ * M i = 1)
    (X : ∀ i, (α i → ℝ) →₂[std (α i)] ℝ) (hX : UniformlyGraded α X) :
    UniformlyGraded β (fun i => roleGaussianPullback (M i) (hiso i) (X i)) := by
  obtain ⟨d,A,hS,hA⟩ := hX
  refine ⟨d,fun i k => wordTensor (M i) k.val *ᵥ A i k,fun i k => wordTensor_symmetry (M i) (hS i k),
    fun i => ?_⟩
  change gradedChaos (fun k => wordTensor (M i) k.val *ᵥ A i k) = roleGaussianPullback (M i) (hiso i) (X i)
  rw [← hA i]
  simp only [gradedChaos,map_sum,roleGaussianPullback_chaosL2]

#print axioms PrimitiveFiniteForm.roleMap_physical
end Green17.SymmetricChaos
