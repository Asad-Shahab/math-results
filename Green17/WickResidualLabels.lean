module
public import Green17.PrimitiveWickRecurrence

public section
open WithLp Filter MeasureTheory
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos

variable {J : Type*} [Fintype J] [DecidableEq J] {q d : ℕ}

@[expose] noncomputable def residualTag (tag : Fin (q+d) → J) (j : EqualGrade tag) :
    Fin q → {k // k ≠ j.val} :=
  fun x => otherTag tag j.val ((freeMap tag j).symm x)

@[expose] noncomputable def residualFiber (tag : Fin (q+d) → J) (j : EqualGrade tag)
    (k : {k // k ≠ j.val}) :
    {x // tag x = k.val} ≃ {x : Fin q // residualTag tag j x = k} :=
  (otherFiberEquiv tag j.val k).trans <|
    (freeMap tag j).subtypeEquiv (fun x => by simp [residualTag])

@[expose] noncomputable def residualFactor {ι : Type*} (tag : Fin (q+d) → J)
    (F : (j : J) → ({x // tag x = j} → ι) → ℝ)
    (j : EqualGrade tag) (k : {k // k ≠ j.val})
    (u : {x : Fin q // residualTag tag j x = k} → ι) : ℝ :=
  F k.val (u ∘ residualFiber tag j k)

/-- Removing a whole matched block does not create a new type of factor:
the remaining tensor is again literally labeled by the remaining blocks. -/
theorem freeFactor_eq_labeledResidual {ι : Type*} (tag : Fin (q+d) → J)
    (F : (j : J) → ({x // tag x = j} → ι) → ℝ)
    (j : EqualGrade tag) (v : Fin q → ι) :
    freeFactor tag F j v = labeledTensor (residualTag tag j) (residualFactor tag F j) v := by
  unfold freeFactor remainingFactor labeledTensor residualFactor
  apply Finset.prod_congr rfl
  intro k _
  congr 1

theorem symmetric_reenumerate {ι : Type*} {D E : ℕ} (h : D=E)
    (g : Fin D ≃ Fin E) (A : (Fin D → ι) → ℝ) (hA : Symmetric A)
    (w : Fin E → ι) : A (w ∘ g) = transportArray h A w := by
  subst E
  exact hA w g

theorem matchedFactor_literalPrimitive
    {I : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)]
    (tag : Fin (q+d) → J) (D : J → ℕ) (enum : ∀ j, Fin (D j) ≃ {x // tag x = j})
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (i : I) (j : EqualGrade tag) (h : D j.val=d) :
    matchedFactor tag (literalPrimitiveFactor ιs tag D enum B i) j =
      transportArray h ((B j.val).val i).val.ofLp := by
  funext w
  change ((B j.val).val i).val.ofLp (w ∘ (enum j.val).trans (matchedMap tag j)) =
    transportArray h ((B j.val).val i).val.ofLp w
  exact symmetric_reenumerate h _ _ ((B j.val).val i).property w

/-- The exact covariance coefficients in whole-block matching converge to
the Hilbert-limit covariance, with the degree factorial normalization. -/
theorem tendsto_primitiveCovariance
    {I : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)]
    (U : Ultrafilter I) {D : ℕ}
    (A B : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) D)) :
    Tendsto (fun i => (D.factorial : ℝ) *
      ∑ w, (A.val i).val.ofLp w * (B.val i).val.ofLp w) (U : Filter I)
      (𝓝 ((D.factorial : ℝ) * ⟪HilbertUltra.familyClass _ U A, HilbertUltra.familyClass _ U B⟫_ℝ)) := by
  have h := (HilbertUltra.tendsto_inner_familyClass _ U A B).const_mul (D.factorial : ℝ)
  convert h using 1
  funext i
  congr 1
  change (∑ w, (A.val i).val.ofLp w * (B.val i).val.ofLp w) =
    ⟪(A.val i).val, (B.val i).val⟫_ℝ
  rw [PiLp.inner_apply]
  simp [Real.inner_apply, mul_comm]

/-- Any positive total number of unmatched tensor slots contributes
zero to an expected labeled Wick expression. -/
theorem integral_chaos_posDegree_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : ℕ} (hD : 0 < D) (A : (Fin D → ι) → ℝ) :
    (∫ x, chaos A x ∂HermiteProduct.std ι) = 0 := by
  have hf := integral_chaos_mul_different_degrees (Nat.ne_of_gt hD) A
    (fun _ : Fin 0 → ι => (1:ℝ))
  calc
    _ = ∫ x, chaos A x * chaos (d := 0) (fun _ : Fin 0 → ι => (1:ℝ)) x
      ∂HermiteProduct.std ι := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        change chaos A x = chaos A x * chaos (d := 0) (fun _ : Fin 0 → ι => (1:ℝ)) x
        rw [chaos_zero_const, mul_one]
    _ = _ := hf

#print axioms integral_chaos_posDegree_zero
#print axioms tendsto_primitiveCovariance
#print axioms freeFactor_eq_labeledResidual
#print axioms matchedFactor_literalPrimitive
end Green17.SymmetricChaos
