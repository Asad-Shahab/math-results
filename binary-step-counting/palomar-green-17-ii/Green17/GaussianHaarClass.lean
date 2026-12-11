module
public import Green17.GaussianPrefix
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Nondegenerate finite common Gaussian draws have the Lebesgue null sets. -/
public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators Topology
namespace Green17.GaussianPrefix

private theorem pi_const_ac_fin (μ ν : Measure ℝ) [SigmaFinite μ] [SigmaFinite ν]
    (h : μ ≪ ν) (n : ℕ) :
    (Measure.pi fun _ : Fin n => μ) ≪ (Measure.pi fun _ : Fin n => ν) := by
  induction n with
  | zero =>
    rw [Measure.pi_of_empty, Measure.pi_of_empty]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hm := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm.map_eq
    have hn := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => ν) 0).symm.map_eq
    rw [← hm, ← hn]
    exact (h.prod ih).map e.symm.measurable

private theorem pi_const_ac {ι : Type*} [Fintype ι] (μ ν : Measure ℝ)
    [SigmaFinite μ] [SigmaFinite ν] (h : μ ≪ ν) :
    (Measure.pi fun _ : ι => μ) ≪ (Measure.pi fun _ : ι => ν) := by
  let e := (Fintype.equivFin ι).symm
  rw [← Measure.pi_map_piCongrLeft e (fun _ => μ),
    ← Measure.pi_map_piCongrLeft e (fun _ => ν)]
  exact (pi_const_ac_fin μ ν h _).map (MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e).measurable

private theorem stdGaussian_euclidean_eq {ι : Type*} [Fintype ι] :
    stdGaussian (EuclideanSpace ℝ ι) =
      (Measure.pi fun _ : ι => gaussianReal 0 1).map (WithLp.toLp 2) := by
  classical
  rw [stdGaussian_eq_map_pi_orthonormalBasis (EuclideanSpace.basisFun ι ℝ)]
  congr 1
  funext x
  exact (EuclideanSpace.basisFun ι ℝ).sum_repr (WithLp.toLp 2 x)

theorem stdGaussian_euclidean_ac_volume {ι : Type*} [Fintype ι] :
    stdGaussian (EuclideanSpace ℝ ι) ≪ volume ∧
    volume ≪ stdGaussian (EuclideanSpace ℝ ι) := by
  rw [stdGaussian_euclidean_eq, ← (PiLp.volume_preserving_toLp ι).map_eq]
  constructor
  · exact (pi_const_ac _ _ (gaussianReal_absolutelyContinuous 0 one_ne_zero)).map
      (PiLp.volume_preserving_toLp ι).measurable
  · exact (pi_const_ac _ _ (gaussianReal_absolutelyContinuous' 0 one_ne_zero)).map
      (PiLp.volume_preserving_toLp ι).measurable

theorem commonDraw_ac_volume {ι : Type*} [Fintype ι] (c : ℝ) (hc : 0 < c) :
    commonDraw (ι := ι) c ≪ volume ∧ volume ≪ commonDraw (ι := ι) c := by
  unfold commonDraw
  have hc' := (Real.sqrt_pos.mpr hc).ne'
  have hm : Measurable (fun x : EuclideanSpace ℝ ι => √c • x) := by fun_prop
  obtain ⟨h₁, h₂⟩ := stdGaussian_euclidean_ac_volume (ι := ι)
  have h₁ := h₁.map hm
  have h₂ := h₂.map hm
  have hmap : (volume : Measure (EuclideanSpace ℝ ι)).map (fun x => √c • x) =
      ENNReal.ofReal |(√c ^ Module.finrank ℝ (EuclideanSpace ℝ ι))⁻¹| • volume :=
    Measure.map_addHaar_smul volume hc'
  rw [hmap] at h₁ h₂
  have hne : ENNReal.ofReal (|(√c ^ Module.finrank ℝ (EuclideanSpace ℝ ι))⁻¹|) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (abs_pos.mpr (inv_ne_zero (pow_ne_zero _ hc')))
  exact ⟨h₁.trans Measure.smul_absolutelyContinuous, (Measure.absolutelyContinuous_smul hne).trans h₂⟩

#print axioms stdGaussian_euclidean_ac_volume
#print axioms commonDraw_ac_volume
end Green17.GaussianPrefix
