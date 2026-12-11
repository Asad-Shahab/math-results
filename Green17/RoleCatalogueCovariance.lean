module
public import Green17.RoleLocalJointModel

public section
open Filter Matrix WithLp
open scoped Topology BigOperators InnerProductSpace Matrix.Norms.L2Operator
namespace Green17.SymmetricChaos

variable {I : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]

@[expose] noncomputable def primitivePairCovariance (U : Ultrafilter I) {d e : ℕ}
    (A : GradeFamilies ιs d) (B : GradeFamilies ιs e) : ℝ :=
  if h : e=d then primitiveCovarianceLimit ιs U h A B else 0

theorem primitivePairCovariance_transport (U : Ultrafilter I) {d e d' e' : ℕ}
    (A : GradeFamilies ιs d) (B : GradeFamilies ιs e) (ha : d=d') (hb : e=e') :
    primitivePairCovariance ιs U (transportGradeFamilies ιs ha A) (transportGradeFamilies ιs hb B) =
      primitivePairCovariance ιs U A B := by subst d'; subst e'; rfl

theorem catalogue_covariance_index (U : Ultrafilter ℕ) (ιn : ℕ → Type*)
    [∀ i, Fintype (ιn i)] [∀ i, DecidableEq (ιn i)]
    (F : ℕ → PrimitiveFiniteForm U ιn) (m n : ℕ) (a : (F m).J) (b : (F n).J) :
    primitiveListCovariance ιn U (catalogueDegrees U ιn F) (catalogueFamilies U ιn F)
        (primitiveCatalogueIndex U ιn F ⟨m,a⟩) (primitiveCatalogueIndex U ιn F ⟨n,b⟩) =
      primitivePairCovariance ιn U ((F m).B a) ((F n).B b) := by
  let x := primitiveCatalogueIndex U ιn F ⟨m,a⟩
  let y := primitiveCatalogueIndex U ιn F ⟨n,b⟩
  change primitivePairCovariance ιn U (catalogueFamilies U ιn F x) (catalogueFamilies U ιn F y) = _
  exact (primitivePairCovariance_transport ιn U (catalogueFamilies U ιn F x) (catalogueFamilies U ιn F y)
    (catalogueDegrees_index U ιn F m a) (catalogueDegrees_index U ιn F n b)).symm.trans (by
      rw [catalogueFamilies_index U ιn F m a, catalogueFamilies_index U ιn F n b])

variable (α β γ : I → Type*)
  [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
  [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
  [∀ i, Fintype (γ i)] [∀ i, DecidableEq (γ i)]

theorem rolePairCovariance_tendsto (U : Ultrafilter I)
    (M : ∀ i, Matrix (γ i) (α i) ℝ) (N : ∀ i, Matrix (γ i) (β i) ℝ)
    {C D : ℝ} (hC : 0 ≤ C) (hM : ∀ i, ‖M i‖ ≤ C)
    (hD : 0 ≤ D) (hN : ∀ i, ‖N i‖ ≤ D)
    {d : ℕ} (a : GradeFamilies α d) (b : GradeFamilies β d) :
    Tendsto (fun i => (d.factorial : ℝ) *
      ((a.val i).val.ofLp ⬝ᵥ (wordTensor ((M i)ᵀ*N i) d *ᵥ (b.val i).val.ofLp)))
      (U : Filter I) (𝓝 (primitivePairCovariance γ U
        (roleTensorFamilies α γ M hC hM a) (roleTensorFamilies β γ N hD hN b))) := by
  let A := roleTensorFamilies α γ M hC hM a
  let B := roleTensorFamilies β γ N hD hN b
  have hi := (HilbertUltra.tendsto_inner_familyClass _ U A B).const_mul (d.factorial : ℝ)
  have he (i : I) : ⟪A.val i,B.val i⟫_ℝ =
    ((a.val i).val.ofLp ⬝ᵥ (wordTensor ((M i)ᵀ*N i) d *ᵥ (b.val i).val.ofLp)) :=
    roleTensorGrade_crossInner (M i) (N i) (a.val i) (b.val i)
  simp_rw [he] at hi
  unfold primitivePairCovariance
  rw [dite_eq_left rfl]
  exact hi

#print axioms catalogue_covariance_index
#print axioms rolePairCovariance_tendsto
end Green17.SymmetricChaos
