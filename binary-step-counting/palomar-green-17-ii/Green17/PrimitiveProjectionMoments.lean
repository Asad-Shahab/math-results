module
public import Green17.PrimitiveGaussianReference

public section
open MeasureTheory Filter WithLp Matrix
open scoped BigOperators Topology InnerProductSpace MatrixOrder
namespace Green17.SymmetricChaos
open HermiteProduct

variable {J X : Type*} [Fintype J] [MeasurableSpace X]

theorem finiteLinearPower_expand (c : J → ℝ) (y : J → ℝ) (p : ℕ) :
    (∑ j, c j*y j)^p =
      ∑ u : Fin p → J, (∏ r, c (u r)) * ((List.ofFn u).map y).prod := by
  classical
  have hh := Fintype.prod_sum (fun (_ : Fin p) (j : J) => c j*y j)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hh
  rw [hh]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.prod_mul_distrib, List.map_ofFn, List.prod_ofFn]
  rfl

theorem finiteLinearPower_mean {μ : Measure X}
    (c : J → ℝ) (Y : J → X → ℝ) (p : ℕ)
    (h : ∀ u : Fin p → J, Integrable (fun x => ((List.ofFn u).map (fun j => Y j x)).prod) μ) :
    (∫ x, (∑ j, c j*Y j x)^p ∂μ) =
      ∑ u : Fin p → J, (∏ r, c (u r)) * (∫ x, ((List.ofFn u).map (fun j => Y j x)).prod ∂μ) := by
  simp_rw [finiteLinearPower_expand]
  rw [integral_finsetSum _ (fun u _ => (h u).const_mul _)]
  simp only [integral_const_mul]

theorem finiteLinearPower_integrable {μ : Measure X}
    (c : J → ℝ) (Y : J → X → ℝ) (p : ℕ)
    (h : ∀ u : Fin p → J, Integrable (fun x => ((List.ofFn u).map (fun j => Y j x)).prod) μ) :
    Integrable (fun x => (∑ j, c j*Y j x)^p) μ := by
  simp_rw [finiteLinearPower_expand]
  exact integrable_finsetSum _ (fun u _ => (h u).const_mul _)

variable [DecidableEq J]
variable {I : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]

theorem primitive_monomial_integrable
    (U : Ultrafilter I) (D : J → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (L : List J) (i : I) :
    Integrable (fun x : ιs i → ℝ => (L.map (fun j => chaos ((B j).val i).val.ofLp x)).prod)
      (std (ιs i)) := by
  have h := primitiveWickLinear_integrable ιs U D hD B hB
    (monomialWickExpansion (primitiveListCovariance ιs U D B) L) i
  simpa only [monomialWickExpansion_eval] using h

theorem linear_gaussian_monomial_integrable (M : Matrix J J ℝ) (L : List J) :
    Integrable (fun x : J → ℝ => (L.map (fun j => ∑ k, M j k*x k)).prod) (std J) := by
  let U : Ultrafilter Unit := pure ()
  let A : J → (Fin 1 → J) → ℝ := fun j w => M j (w 0)
  let B := fun j => constantLinearPrimitive (A j)
  have h := primitive_monomial_integrable (fun _ : Unit => J) U (fun _ => 1)
    (fun _ => Nat.one_pos) B (fun j => degree_one_is_primitive _ U (B j)) L ()
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  have hv : (fun j => chaos (A j) x) = fun j => ∑ k, M j k*x k := by
    funext j
    exact chaos_linear_dot (A j) x
  change (L.map (fun j => chaos (A j) x)).prod = _
  rw [hv]

theorem primitive_projection_moment_limit
    (U : Ultrafilter I) (D : J → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (c : J → ℝ) (p : ℕ) :
    let S := Matrix.of (primitiveListCovariance ιs U D B)
    Tendsto (fun i => ∫ x : ιs i → ℝ, (∑ j, c j * chaos ((B j).val i).val.ofLp x)^p
        ∂std (ιs i)) (U : Filter I)
      (𝓝 (∫ x : J → ℝ, (∑ j, c j * ∑ k, CFC.sqrt S j k*x k)^p ∂std J)) := by
  dsimp only
  let S := Matrix.of (primitiveListCovariance ιs U D B)
  have ha (i : I) := finiteLinearPower_mean (μ := std (ιs i)) c
    (fun j x => chaos ((B j).val i).val.ofLp x) p
    (fun u => primitive_monomial_integrable ιs U D hD B hB (List.ofFn u) i)
  have hb := finiteLinearPower_mean (μ := std J) c
    (fun j x => ∑ k, CFC.sqrt S j k * x k) p
    (fun u => linear_gaussian_monomial_integrable (CFC.sqrt S) (List.ofFn u))
  change Tendsto (fun i => ∫ x : ιs i → ℝ, (∑ j, c j * chaos ((B j).val i).val.ofLp x)^p
    ∂std (ιs i)) (U : Filter I)
    (𝓝 (∫ x : J → ℝ, (∑ j, c j * ∑ k, CFC.sqrt S j k*x k)^p ∂std J))
  rw [hb]
  simp_rw [ha]
  exact tendsto_finsetSum _ (fun u _ =>
    (primitive_moments_gaussian_reference ιs U D hD B hB (List.ofFn u)).const_mul _)

#print axioms primitive_projection_moment_limit
end Green17.SymmetricChaos
