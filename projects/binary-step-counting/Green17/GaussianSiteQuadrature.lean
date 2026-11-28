module
public import Green17.FiniteHybridQuartic
public import Mathlib.MeasureTheory.Integral.Prod

public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Green17

@[expose] def gaussianPairMode (k : Fin 3) (x : ℝ × ℝ) : ℝ :=
  (if k = 1 then x.1 else 1) * (if k = 2 then x.2 else 1)

@[expose] noncomputable def gaussianPairMeasure : Measure (ℝ × ℝ) :=
  (gaussianReal 0 1).prod (gaussianReal 0 1)

instance : IsProbabilityMeasure gaussianPairMeasure :=
  inferInstanceAs (IsProbabilityMeasure ((gaussianReal 0 1).prod (gaussianReal 0 1)))

@[simp] theorem gaussianPairMode_at_atoms (k : Fin 3) (x : HybridAtom) :
    gaussianPairMode k (quarticGaussAtom x.1, quarticGaussAtom x.2) = hybridMode true k x := by
  simp [gaussianPairMode, hybridMode, hybridModeLeft, hybridModeRight]

private theorem mode_factor_power {p : ℕ} (w : Fin p → Fin 3) (x : ℝ × ℝ) :
    (∏ j, gaussianPairMode (w j) x) =
      x.1^((Finset.univ.filter fun j => w j = 1).card) *
      x.2^((Finset.univ.filter fun j => w j = 2).card) := by
  simp only [gaussianPairMode, Finset.prod_mul_distrib]
  rw [Finset.prod_ite, Finset.prod_ite]
  simp

theorem gaussianPairMode_integrable {p : ℕ} (w : Fin p → Fin 3) :
    Integrable (fun x => ∏ j, gaussianPairMode (w j) x) gaussianPairMeasure := by
  simp_rw [mode_factor_power]
  exact (gaussianStandard_integrable_pow _).mul_prod (gaussianStandard_integrable_pow _)

theorem gaussianPairMode_moment {p : ℕ} (hp : p ≤ 4) (w : Fin p → Fin 3) :
    (∫ x, ∏ j, gaussianPairMode (w j) x ∂gaussianPairMeasure) =
      ∑ a, hybridAtomMass true a * ∏ j, hybridMode true (w j) a := by
  let r := (Finset.univ.filter fun j => w j = 1).card
  let s := (Finset.univ.filter fun j => w j = 2).card
  have hb (i : Fin 3) : (Finset.univ.filter fun j => w j = i).card < 5 := by
    have h := Finset.card_filter_le (s := (Finset.univ : Finset (Fin p))) (fun j => w j = i)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    omega
  calc
    _ = (∫ x : ℝ, x^r ∂gaussianReal 0 1) * (∫ x : ℝ, x^s ∂gaussianReal 0 1) := by
      simp_rw [mode_factor_power]
      exact integral_prod_mul _ _
    _ = (∑ a, quarticGaussWeight a * quarticGaussAtom a ^ r) *
        (∑ a, quarticGaussWeight a * quarticGaussAtom a ^ s) := by
      rw [quarticGaussQuadrature ⟨r, hb 1⟩, quarticGaussQuadrature ⟨s, hb 2⟩]
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      simp only [hybridAtomMass, Bool.true_eq, ite_true, ← gaussianPairMode_at_atoms,
        mode_factor_power]
      dsimp [r, s]
      ring

#print axioms gaussianPairMode_moment
end Green17
