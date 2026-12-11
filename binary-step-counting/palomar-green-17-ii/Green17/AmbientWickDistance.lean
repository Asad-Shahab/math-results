module
public import Green17.AmbientWickMoments

public section
open MeasureTheory ProbabilityTheory Filter Matrix WithLp
open scoped BigOperators Topology
namespace Green17.SymmetricChaos
open HermiteProduct

variable {I J : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]

def negateWickTerms (T : WickLinearCombination J) : WickLinearCombination J :=
  T.map fun (c,L) => (-c,L)

theorem wickLinearEval_negateWickTerms (K : J → J → ℝ) (x : J → ℝ) (T : WickLinearCombination J) :
    wickLinearEval K x (negateWickTerms T) = -wickLinearEval K x T := by
  induction T with
  | nil => simp [negateWickTerms,wickLinearEval]
  | cons t T ih =>
    rcases t with ⟨c,L⟩
    change -c * covarianceWick K x L + wickLinearEval K x (negateWickTerms T) =
      -(c * covarianceWick K x L + wickLinearEval K x T)
    rw [ih]
    ring

theorem canonicalWickLinear_append (D : J → ℕ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (i : I) (T R : WickLinearCombination J) :
    canonicalWickLinear ιs D B i (T ++ R) =
      canonicalWickLinear ιs D B i T + canonicalWickLinear ιs D B i R := by
  induction T with
  | nil => simp [canonicalWickLinear]
  | cons t T ih =>
    rcases t with ⟨c,L⟩
    simp only [List.cons_append,canonicalWickLinear,ih,add_assoc]

theorem canonicalWickLinear_negateWickTerms (D : J → ℕ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (i : I) (T : WickLinearCombination J) :
    canonicalWickLinear ιs D B i (negateWickTerms T) = -canonicalWickLinear ιs D B i T := by
  induction T with
  | nil => simp [negateWickTerms,canonicalWickLinear]
  | cons t T ih =>
    rcases t with ⟨c,L⟩
    simp only [negateWickTerms,List.map_cons,canonicalWickLinear,neg_smul,neg_add_rev]
    rw [show List.map (fun (t : ℝ × List J) => (-t.1,t.2)) T = negateWickTerms T from rfl,ih]
    exact add_comm _ _

variable [Fintype J] [DecidableEq J]

/-- The comparison holds on differences, so equal physical limits have equal
ambient constructions. Both representatives are chosen on the same law. -/
theorem ambient_wickLinear_dist_limit
    (U : Ultrafilter I) (D : ℕ → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (ν : ProbabilityMeasure (ℕ → ℝ)) (f : J → ℕ)
    (hν : (ν.map (fun x => toLp 2 (fun j => x (f j))) : Measure (EuclideanSpace ℝ J)) =
        multivariateGaussian 0 (Matrix.of (primitiveListCovariance ιs U (D ∘ f) (fun j => B (f j)))))
    (T R : WickLinearCombination J)
    (v w : (ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ)
    (hv : (v : (ℕ → ℝ) → ℝ) =ᵐ[(ν : Measure (ℕ → ℝ))]
      fun x => wickLinearEval (primitiveListCovariance ιs U (D ∘ f) (fun j => B (f j))) (fun j => x (f j)) T)
    (hw : (w : (ℕ → ℝ) → ℝ) =ᵐ[(ν : Measure (ℕ → ℝ))]
      fun x => wickLinearEval (primitiveListCovariance ιs U (D ∘ f) (fun j => B (f j))) (fun j => x (f j)) R) :
    Tendsto (fun i => dist (canonicalWickLinear ιs (D ∘ f) (fun j => B (f j)) i T)
        (canonicalWickLinear ιs (D ∘ f) (fun j => B (f j)) i R)) (U : Filter I) (𝓝 (dist v w)) := by
  obtain ⟨d,hd,hlim⟩ := ambient_wickLinear_norm_limit ιs U D hD B hB ν f hν
    (T ++ negateWickTerms R)
  have he : d = v-w := by
    apply Lp.ext
    filter_upwards [hd,hv,hw,Lp.coeFn_sub v w] with x hx h1 h2 h3
    rw [h3]
    change d x = v x - w x
    rw [h1,h2,hx,wickLinearEval_append,wickLinearEval_negateWickTerms,sub_eq_add_neg]
  rw [he] at hlim
  simp only [dist_eq_norm, canonicalWickLinear_append, canonicalWickLinear_negateWickTerms,
    sub_eq_add_neg] at hlim ⊢
  exact hlim

#print axioms ambient_wickLinear_dist_limit
end Green17.SymmetricChaos
