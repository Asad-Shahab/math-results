module
public import Green17.GaussianSiteQuadrature
public import Green17.ProductMomentTransfer
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.MeasurableSpace.Instances

public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace Green17

abbrev RoleHybridSite : Bool → Type
  | false => Fin 3
  | true => ℝ × ℝ

instance roleHybridSiteMeasurable : (b : Bool) → MeasurableSpace (RoleHybridSite b)
  | false => inferInstanceAs (MeasurableSpace (Fin 3))
  | true => inferInstanceAs (MeasurableSpace (ℝ × ℝ))

@[expose] noncomputable def ternaryRoleMeasure : Measure (Fin 3) :=
  (1/3 : ℝ≥0∞) • Measure.count

instance : IsFiniteMeasure ternaryRoleMeasure :=
  Measure.smul_finite _ (by norm_num)

@[expose] noncomputable def roleHybridSiteMeasure (b : Bool) : Measure (RoleHybridSite b) :=
  match b with
  | true => gaussianPairMeasure
  | false => ternaryRoleMeasure

instance (b : Bool) : IsFiniteMeasure (roleHybridSiteMeasure b) := by
  cases b
  · change IsFiniteMeasure ternaryRoleMeasure
    infer_instance
  · change IsFiniteMeasure gaussianPairMeasure
    infer_instance

@[expose] noncomputable def roleHybridSiteMode (b : Bool) (k : Fin 3) :
    RoleHybridSite b → ℝ :=
  match b with
  | true => gaussianPairMode k
  | false => ternaryNoiseScore k

theorem roleHybridSiteMode_integrable {p : ℕ} (b : Bool) (w : Fin p → Fin 3) :
    Integrable (fun x => ∏ j, roleHybridSiteMode b (w j) x) (roleHybridSiteMeasure b) := by
  cases b
  · change Integrable (fun x : Fin 3 => ∏ j, ternaryNoiseScore (w j) x)
      ternaryRoleMeasure
    exact Integrable.of_finite
  · exact gaussianPairMode_integrable w

theorem roleHybridSiteMode_moment {p : ℕ} (hp : p ≤ 4) (b : Bool) (w : Fin p → Fin 3) :
    (∫ x, ∏ j, roleHybridSiteMode b (w j) x ∂roleHybridSiteMeasure b) =
      ∑ a, hybridAtomMass b a * ∏ j, hybridMode b (w j) a := by
  cases b
  · change (∫ x : Fin 3, ∏ j, ternaryNoiseScore (w j) x ∂ternaryRoleMeasure) = _
    have hsing (a : Fin 3) : ternaryRoleMeasure.real {a} = ternaryNoiseWeight a := by
      simp [ternaryRoleMeasure, Measure.real, ternaryNoiseWeight]
    have hi : Integrable (fun x : Fin 3 => ∏ j, ternaryNoiseScore (w j) x) ternaryRoleMeasure :=
      Integrable.of_finite
    rw [integral_fintype hi]
    simp only [hsing, smul_eq_mul]
    have hu : ∑ a : Fin 3, ternaryNoiseWeight a = 1 := by
      norm_num [Fin.sum_univ_three, ternaryNoiseWeight]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    calc
      _ = (ternaryNoiseWeight a * ∏ j, ternaryNoiseScore (w j) a) *
          ∑ b, ternaryNoiseWeight b := by rw [hu, mul_one]
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        simp [hybridAtomMass, hybridMode, hybridModeLeft, hybridModeRight]
        ring
  · exact gaussianPairMode_moment hp w

/-- The rolewise hybrid of genuine normal and ternary input blocks has a
dimension-free fourth moment bound at each fixed block degree. -/
theorem roleHybridMode_fourth {n : ℕ} (b : Fin n → Bool)
    (d : ℕ) (c : (Fin n → Fin 3) → ℝ) (hc : ∀ k, d < varyingDegree k → c k = 0) :
    (∫ x : (i : Fin n) → RoleHybridSite (b i),
      (∑ k, c k * ∏ i, roleHybridSiteMode (b i) (k i) (x i))^4
      ∂Measure.pi (fun i => roleHybridSiteMeasure (b i))) ≤
      ((36:ℝ)^(2*d) * ∑ k, (c k)^2)^2 := by
  rw [productMode_integral_eq_weight_sum (fun i => roleHybridSiteMeasure (b i))
    (fun i => hybridAtomMass (b i)) (fun i => roleHybridSiteMode (b i))
    (fun i => hybridMode (b i)) c
    (fun i => roleHybridSiteMode_integrable (b i)) (fun i => roleHybridSiteMode_moment le_rfl (b i))]
  exact finiteHybrid_quartic b d c hc

/-- The hybrid row has exact squared coefficient energy, including masked expansions. -/
theorem roleHybridMode_second {n : ℕ} (b : Fin n → Bool)
    (c : (Fin n → Fin 3) → ℝ) :
    (∫ x : (i : Fin n) → RoleHybridSite (b i),
      (∑ k, c k * ∏ i, roleHybridSiteMode (b i) (k i) (x i))^2
      ∂Measure.pi (fun i => roleHybridSiteMeasure (b i))) = ∑ k, (c k)^2 := by
  rw [productMode_integral_eq_weight_sum (fun i => roleHybridSiteMeasure (b i))
    (fun i => hybridAtomMass (b i)) (fun i => roleHybridSiteMode (b i))
    (fun i => hybridMode (b i)) c
    (fun i => roleHybridSiteMode_integrable (b i)) (fun i => roleHybridSiteMode_moment (by decide) (b i))]
  exact varyingModeSum_energy (fun i => hybridAtomMass (b i)) (fun i => hybridMode (b i))
    (fun i => hybridMode_orthogonal (b i)) c

theorem roleHybridMode_integrable_pow {n : ℕ} (b : Fin n → Bool)
    (c : (Fin n → Fin 3) → ℝ) (p : ℕ) :
    Integrable (fun x : (i : Fin n) → RoleHybridSite (b i) =>
      (∑ k, c k * ∏ i, roleHybridSiteMode (b i) (k i) (x i))^p)
      (Measure.pi (fun i => roleHybridSiteMeasure (b i))) := by
  simp_rw [wordMode_power_expand]
  exact integrable_finsetSum _ (fun w _ => (Integrable.fintype_prod_dep
    (fun i => roleHybridSiteMode_integrable (b i) (fun j => w j i))).const_mul _)

#print axioms roleHybridMode_second
#print axioms roleHybridMode_integrable_pow
#print axioms roleHybridMode_fourth
end Green17
