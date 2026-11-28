module
public import Green17.PhysicalSliceExpansion

public section
open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct

variable {S B A : Type*} [Fintype S] [Fintype B]

/-- The independent normal atoms of a finite physical space give exactly
independent standard Gaussian vectors site by site. -/
theorem std_gaussian_bySite :
    MeasurePreserving (fun (x : S × B → ℝ) s => toLp 2 (fun b => x (s,b)))
      (std (S × B)) (Measure.pi fun _ : S => stdGaussian (EuclideanSpace ℝ B)) := by
  letI : IsProbabilityMeasure (std B) := by unfold std; infer_instance
  let q (x : S × B → ℝ) (s : S) (b : B) := x (s,b)
  have hq : Measurable q := Measurable.of_eval fun s => Measurable.of_eval fun b => measurable_pi_apply (s,b)
  let p (y : S → B → ℝ) (k : S × B) := y k.1 k.2
  have hp : Measurable p := Measurable.of_eval fun k =>
    (measurable_pi_apply k.2).comp (measurable_pi_apply k.1)
  have hc : (Measure.pi (fun _ : S => std B)).map p = std (S × B) := by
    refine (Measure.pi_eq fun E hE => ?_).symm
    rw [Measure.map_apply hp (MeasurableSet.pi Set.countable_univ (fun i _ => hE i))]
    have he : p ⁻¹' (Set.univ.pi E) = Set.univ.pi (fun s => Set.univ.pi (fun b => E (s,b))) := by
      ext y
      simp only [Set.mem_preimage,Set.mem_univ_pi,p,Prod.forall]
    rw [he,Measure.pi_pi,Fintype.prod_prod_type]
    simp only [std,Measure.pi_pi]
  have hqc : (std (S × B)).map q = Measure.pi (fun _ : S => std B) := by
    rw [← hc,Measure.map_map hq hp]
    exact Measure.map_id
  have hLp : Measurable (fun x : B → ℝ => toLp 2 x) := (PiLp.continuous_toLp 2 _).measurable
  have hM : Measurable (fun (y : S → B → ℝ) s => toLp 2 (y s)) :=
    Measurable.of_eval fun s => hLp.comp (measurable_pi_apply s)
  refine ⟨hM.comp hq,?_⟩
  change ((std (S × B)).map ((fun (y : S → B → ℝ) s => toLp 2 (y s)) ∘ q)) = _
  have hE : (std B).map (fun x : B → ℝ => toLp 2 x) = stdGaussian (EuclideanSpace ℝ B) :=
    map_pi_eq_stdGaussian
  letI : IsProbabilityMeasure ((std B).map (fun x : B → ℝ => toLp 2 x)) := hE ▸ inferInstance
  rw [← Measure.map_map hM hq,hqc,Measure.pi_map_pi (fun _ => hLp.aemeasurable)]
  simp only [hE]

variable [Fintype A] [DecidableEq S] [DecidableEq B]
theorem siteBlockLift_mulVec_at (M : Matrix B A ℝ)
    (x : S × A → ℝ) (s : S) (b : B) :
    ((siteBlockLift (S := S) M) *ᵥ x) (s,b) = (M *ᵥ fun a => x (s,a)) b := by
  classical
  rw [Matrix.mulVec,dotProduct, Fintype.sum_prod_type]
  simp only [siteBlockLift,Matrix.mulVec,dotProduct]
  rw [Finset.sum_eq_single s]
  · simp
  · intro s' _ hs
    simp [Ne.symm hs]
  · simp

#print axioms std_gaussian_bySite
#print axioms siteBlockLift_mulVec_at
end Green17.PhaseHaar
