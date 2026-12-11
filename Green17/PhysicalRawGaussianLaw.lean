module
public import Green17.PhysicalHybridCatalogue
public import Green17.GaussianRoleMarginal

public section
open MeasureTheory ProbabilityTheory Filter Matrix WithLp Complex
open scoped RealInnerProductSpace Topology MatrixOrder
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

theorem matrixEuclideanMap_stdGaussian_gram {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (M : Matrix B A ℝ) :
    (stdGaussian (EuclideanSpace ℝ A)).map (matrixEuclideanMap M) =
      multivariateGaussian 0 (M*Mᵀ) := by
  have hg : (M*Mᵀ).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_self_mul_conjTranspose M
  let f := matrixEuclideanMap M
  apply Measure.ext_of_charFun
  funext t
  have hpair (x : EuclideanSpace ℝ A) : ⟪f x,t⟫ = ⟪x,f.adjoint t⟫ :=
    (f.adjoint_inner_right x t).symm
  have hn : ‖f.adjoint t‖^2 = t ⬝ᵥ ((M*Mᵀ) *ᵥ t) := by
    rw [← real_inner_self_eq_norm_sq,← hpair]
    unfold f
    rw [matrixEuclideanMap_adjoint]
    change inner ℝ (toLp 2 (M *ᵥ (Mᵀ *ᵥ t.ofLp))) t = _
    rw [Matrix.mulVec_mulVec]
    simp [PiLp.inner_apply, Real.inner_apply, dotProduct, mul_comm]
  calc
    _ = charFun (stdGaussian (EuclideanSpace ℝ A)) (f.adjoint t) := by
      rw [charFun_apply,charFun_apply,integral_map f.continuous.aemeasurable (by fun_prop)]
      simp_rw [hpair]
    _ = _ := by
      rw [charFun_stdGaussian,charFun_multivariateGaussian hg]
      simp only [inner_zero_right, ofReal_zero, zero_mul, zero_sub, hn, neg_div]
      rw [← Complex.ofReal_pow,hn]

@[expose] noncomputable def rawGaussianObservationMatrix :
    Matrix (Fin 2 × Fin 3) ternaryPhaseSupport ℝ :=
  fun j a => ternaryRoleGaussianMatrix j.2 a j.1

theorem rawGaussianObservation_matrixEval (x : EuclideanSpace ℝ ternaryPhaseSupport) (j : Fin 2 × Fin 3) :
    matrixEuclideanMap rawGaussianObservationMatrix x j = ternaryGaussianScore j.2 j.1 x := rfl

variable {K : Type} [Encodable K] (m : ℕ)
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (s : ∀ i, Fin m → S i)
variable (D : K → ℕ)
variable (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))

theorem physicalHybridCatalogue_raw_blockLaw (ν : ProbabilityMeasure (ℕ → ℝ))
    (hν : PhysicalHybridMarginals m S U s D A ν) (r : Fin m) :
    ((ν : Measure (ℕ → ℝ)).map (fun x => toLp 2 (fun j : Fin 2 × Fin 3 =>
      x (ternaryMixedRoleLabel (Sum.inl (r,j.1) : PhysicalHybridLabel (K := K) m) j.2)))) =
      (stdGaussian (EuclideanSpace ℝ ternaryPhaseSupport)).map
        (matrixEuclideanMap rawGaussianObservationMatrix) := by
  let f (j : Fin 2 × Fin 3) := ternaryMixedRoleLabel (Sum.inl (r,j.1) : PhysicalHybridLabel (K := K) m) j.2
  change (ν.map (fun x => toLp 2 (fun j => x (f j))) : Measure (EuclideanSpace ℝ (Fin 2 × Fin 3))) = _
  rw [hν (Fin 2 × Fin 3) f,matrixEuclideanMap_stdGaussian_gram]
  congr 1
  ext j l
  change primitiveListCovariance _ U
    (ternaryMixedRoleDegree (physicalHybridDegree m D))
    (ternaryMixedRoleCatalogue S (physicalHybridDegree m D) (physicalHybridFamily m S s D A))
    (f j) (f l) = _
  unfold f
  rw [ternaryMixedRole_covariance_label S U _ _]
  change primitivePairCovariance _ U (ternaryRoleImage S j.2 (physicalRawPrimitive S (fun i => s i r) j.1))
    (ternaryRoleImage S l.2 (physicalRawPrimitive S (fun i => s i r) l.1)) = _
  rw [physicalRawPrimitive_covariance S U _ _ _ _ _ _ true (Filter.Eventually.of_forall fun _ => by simp)]
  simp [rawGaussianObservationMatrix,Matrix.mul_apply]

#print axioms physicalHybridCatalogue_raw_blockLaw
end Green17.PhaseHaar
