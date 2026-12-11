module
public import Green17.RoleChaosEvaluation
public import Green17.RoleLiteralTensor
public import Green17.GaussianRoleMarginal

public section
open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped BigOperators Topology
namespace Green17.SymmetricChaos
open HermiteProduct

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem std_roleProjection_measurePreserving (M : Matrix B A ℝ) (hM : Mᵀ * M = 1) :
    MeasurePreserving (fun x : B → ℝ => Mᵀ *ᵥ x) (std B) (std A) := by
  let l := Green17.matrixEuclideanMap Mᵀ
  let eB := MeasurableEquiv.toLp 2 (B → ℝ)
  let eA := MeasurableEquiv.toLp 2 (A → ℝ)
  have hB : (std B).map eB = stdGaussian (EuclideanSpace ℝ B) := map_pi_eq_stdGaussian
  have hA : (std A).map eA = stdGaussian (EuclideanSpace ℝ A) := map_pi_eq_stdGaussian
  have hL : (stdGaussian (EuclideanSpace ℝ B)).map l = stdGaussian (EuclideanSpace ℝ A) :=
    Green17.matrixEuclideanMap_coisometry Mᵀ (by simpa using hM)
  have hf : (fun x : B → ℝ => Mᵀ *ᵥ x) = eA.symm ∘ l ∘ eB := rfl
  refine ⟨?_,?_⟩
  · rw [hf]
    exact eA.symm.measurable.comp (l.continuous.measurable.comp eB.measurable)
  · rw [hf,← Measure.map_map eA.symm.measurable (l.continuous.measurable.comp eB.measurable),
      ← Measure.map_map l.continuous.measurable eB.measurable, hB,hL,← hA,
      Measure.map_map eA.symm.measurable eA.measurable]
    simp

@[expose] noncomputable def roleGaussianPullback (M : Matrix B A ℝ) (hM : Mᵀ * M = 1) :
    ((A → ℝ) →₂[std A] ℝ) →ₗᵢ[ℝ] ((B → ℝ) →₂[std B] ℝ) :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun x : B → ℝ => Mᵀ *ᵥ x) (std_roleProjection_measurePreserving M hM)

theorem roleGaussianPullback_chaosL2 (M : Matrix B A ℝ) (hM : Mᵀ * M = 1)
    {d : ℕ} (a : (Fin d → A) → ℝ) :
    roleGaussianPullback M hM (chaosL2 a) = chaosL2 (wordTensor M d *ᵥ a) := by
  let f (x : B → ℝ) := Mᵀ *ᵥ x
  have hf : MeasurePreserving f (std B) (std A) := std_roleProjection_measurePreserving M hM
  have hc := Lp.coeFn_compMeasurePreserving (chaosL2 a) hf
  have ha := hf.quasiMeasurePreserving.ae_eq (chaosL2_coefficients_ae a)
  apply Lp.ext
  refine hc.trans (ha.trans ?_)
  filter_upwards [chaosL2_coefficients_ae (wordTensor M d *ᵥ a)] with x hx
  change chaos a (Mᵀ *ᵥ x) = (chaosL2 (wordTensor M d *ᵥ a)) x
  rw [hx,chaos_wordTensor_mulVec M hM]

theorem roleGaussianPullback_canonicalWick (M : Matrix B A ℝ) (hM : Mᵀ * M = 1)
    {J : Type*} (D : J → ℕ) (a : ∀ j, (Fin (D j) → A) → ℝ) (L : List J) :
    roleGaussianPullback M hM (canonicalListWickL2 D a L) =
      canonicalListWickL2 D (fun j => wordTensor M (D j) *ᵥ a j) L := by
  unfold canonicalListWickL2 canonicalWickL2
  rw [roleGaussianPullback_chaosL2,wordTensor_mulVec_canonicalWickArray]

#print axioms roleGaussianPullback_canonicalWick
end Green17.SymmetricChaos
