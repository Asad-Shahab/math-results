module
public import Green17.Gaussian61Covariance
public import Green17.FiniteIIDGaussianCLT

public section
open Filter MeasureTheory ProbabilityTheory WithLp
open scoped Topology BigOperators ENNReal
namespace Green17.GaussianCounting
open Green17 PhaseHaar

abbrev Gaussian61Block (n : ℕ) := Fin n × Fin 2
abbrev Gaussian61Row (n : ℕ) := Gaussian61Block n → ℂ
abbrev Gaussian61RealIndex (n : ℕ) := (Fin 3 × Gaussian61Block n) × Bool
abbrev Gaussian61Sample (n : ℕ) := Gaussian61Block n → ternaryPhaseSupport

@[expose] noncomputable def gaussian61SampleLaw (n : ℕ) : Measure (Gaussian61Sample n) :=
  Measure.pi fun _ => (ternaryPhaseProbability : Measure ternaryPhaseSupport)

instance (n : ℕ) : IsProbabilityMeasure (gaussian61SampleLaw n) := by
  unfold gaussian61SampleLaw
  infer_instance

theorem gaussian61Sample_atom_pos (n : ℕ) (x : Gaussian61Sample n) :
    0 < (gaussian61SampleLaw n).real {x} := by
  unfold gaussian61SampleLaw Measure.real
  rw [Measure.pi_singleton,ENNReal.toReal_prod]
  exact Finset.prod_pos fun i _ => ternaryPhaseProbability_full_support (x i)

@[expose] noncomputable def scoreVector {n : ℕ}
    (x : Gaussian61Sample n) : EuclideanSpace ℝ (Gaussian61RealIndex n) :=
  toLp 2 fun i =>
    let z := orientedScore i.1.2.2 ((x i.1.2).val i.1.1)
    if i.2 then z.im else z.re

theorem scoreVector_centered (n : ℕ) :
    (∫ x, scoreVector x ∂gaussian61SampleLaw n) = 0 := by
  ext u
  let L := EuclideanSpace.proj (𝕜 := ℝ) u
  change L (∫ x, scoreVector x ∂gaussian61SampleLaw n) = 0
  rw [← L.integral_comp_comm Integrable.of_finite]
  let g (x : ternaryPhaseSupport) : ℝ :=
    let s := orientedScore u.1.2.2 (x.val u.1.1)
    if u.2 then s.im else s.re
  have hg : Measurable g := measurable_of_finite _
  change (∫ x, g (x u.1.2) ∂gaussian61SampleLaw n) = 0
  have hproj : Measurable (fun x : Gaussian61Sample n => x u.1.2) := measurable_pi_apply _
  rw [← integral_map hproj.aemeasurable hg.aestronglyMeasurable]
  have H : (gaussian61SampleLaw n).map (fun x : Gaussian61Sample n => x u.1.2) =
      (ternaryPhaseProbability : Measure ternaryPhaseSupport) := by
    unfold gaussian61SampleLaw
    simpa only [Measure.pi_map_eval,measure_univ,Finset.prod_const_one,one_smul] using
      (Measure.pi_map_eval (fun _ : Gaussian61Block n => (ternaryPhaseProbability : Measure ternaryPhaseSupport)) u.1.2)
  rw [H,integral_fintype Integrable.of_finite]
  have h := orientedScore_mean u.1.2.2 u.1.1
  rcases e : u.2 with _ | _
  · have H' := congrArg Complex.re h
    simpa only [Complex.re_sum,Complex.re_ofReal_mul,Complex.zero_re,g,e,Bool.false_eq_true,ite_false,smul_eq_mul] using H'
  · have H' := congrArg Complex.im h
    simpa only [Complex.im_sum,Complex.im_ofReal_mul,Complex.zero_im,g,e,ite_true,smul_eq_mul] using H'

@[expose] def complexRoleRead {n : ℕ} (x : EuclideanSpace ℝ (Gaussian61RealIndex n))
    (j : Fin 3) (k : Gaussian61Block n) : ℂ :=
  ⟨x ((j,k),false),x ((j,k),true)⟩

theorem continuous_complexRoleRead (n : ℕ) :
    Continuous (complexRoleRead (n := n)) := by
  apply continuous_pi
  intro j
  apply continuous_pi
  intro k
  let Q (x : EuclideanSpace ℝ (Gaussian61RealIndex n)) : ℝ × ℝ :=
    (x ((j,k),false), x ((j,k),true))
  have hQ : Continuous Q := (PiLp.continuous_apply 2 _ _).prodMk (PiLp.continuous_apply 2 _ _)
  exact Complex.equivRealProdCLM.symm.continuous.comp hQ

@[expose] noncomputable def gaussian61RealLaw (n : ℕ) : ProbabilityMeasure
    (EuclideanSpace ℝ (Gaussian61RealIndex n)) :=
  finiteIIDGaussianLaw (gaussian61SampleLaw n) scoreVector

/-- Model with independent Gaussian channels and the exact Eq. (18)
real covariance, to be verified by the covariance lemmas. -/
@[expose] noncomputable def gaussian61JointLaw (n : ℕ) : ProbabilityMeasure (Fin 3 → Gaussian61Row n) :=
  (gaussian61RealLaw n).map complexRoleRead

@[expose] noncomputable def gaussian61DiscreteLaw (n m : ℕ) :
    ProbabilityMeasure (Fin 3 → Gaussian61Row n) :=
  (finiteIIDSumLaw (gaussian61SampleLaw n) scoreVector m).map complexRoleRead

theorem gaussian61DiscreteLaw_tendsto (n : ℕ) :
    Tendsto (gaussian61DiscreteLaw n) atTop (𝓝 (gaussian61JointLaw n)) :=
  ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (finiteIIDSumLaw_tendsto_gaussian
    (gaussian61SampleLaw n) (scoreVector (n := n)) (gaussian61Sample_atom_pos n) (scoreVector_centered n))
    (continuous_complexRoleRead n)

theorem complexRoleRead_finiteIIDSum {n m : ℕ} (x : Fin m → Gaussian61Sample n) (j : Fin 3)
    (k : Gaussian61Block n) :
    complexRoleRead (finiteIIDSum (scoreVector (n := n)) m x) j k =
      (↑((Real.sqrt (m : ℝ))⁻¹) : ℂ) *
        ∑ i : Fin m, orientedScore k.2 ((x i k).val j) := by
  have H (u : Gaussian61RealIndex n) : finiteIIDSum (scoreVector (n := n)) m x u =
      (Real.sqrt (m : ℝ))⁻¹ * ∑ i, scoreVector (x i) u := by
    let L := EuclideanSpace.proj (𝕜 := ℝ) u
    change L (finiteIIDSum _ m x) = _
    rw [finiteIIDSum,map_smul,map_sum,smul_eq_mul]
    rfl
  apply Complex.ext
  · simp only [complexRoleRead,H,scoreVector,ofLp_toLp,Bool.false_eq_true,ite_false,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.re_sum,mul_zero,zero_mul,sub_zero]
  · simp only [complexRoleRead,H,scoreVector,ofLp_toLp,ite_true,
      Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.im_sum,zero_mul,add_zero]

#print axioms gaussian61DiscreteLaw_tendsto
end Green17.GaussianCounting
