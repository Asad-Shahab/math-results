module
public import Green17.UniformGradedChaos

public section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace Green17.SymmetricChaos
open HermiteProduct

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem gradedProduct_eval_mul_ae {D E : ℕ}
    {A : (i : Fin D) → (Fin i.val → ι) → ℝ}
    {B : (j : Fin E) → (Fin j.val → ι) → ℝ}
    (ha : ∀ i, Symmetric (A i)) (hb : ∀ j, Symmetric (B j)) :
    (gradedProduct A B : (ι → ℝ) → ℝ) =ᵐ[std ι]
      fun x => (gradedChaos A : (ι → ℝ) → ℝ) x * (gradedChaos B : (ι → ℝ) → ℝ) x := by
  filter_upwards [gradedProduct_ae ha hb, gradedChaos_coefficients_ae A, gradedChaos_coefficients_ae B]
    with x hp hA hB
  rw [hp,hA,hB]

section Varying
variable {I : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]

theorem UniformlyGraded.exists_mul {F G : ∀ i : I, (ιs i → ℝ) →₂[std (ιs i)] ℝ}
    (hF : UniformlyGraded ιs F) (hG : UniformlyGraded ιs G) :
    ∃ H : (i : I) → (ιs i → ℝ) →₂[std (ιs i)] ℝ,
      UniformlyGraded ιs H ∧
      ∀ i, (H i : (ιs i → ℝ) → ℝ) =ᵐ[std (ιs i)]
        fun x => (F i : (ιs i → ℝ) → ℝ) x * (G i : (ιs i → ℝ) → ℝ) x := by
  obtain ⟨D,A,hS,hA⟩ := hF
  obtain ⟨E,B,hT,hB⟩ := hG
  refine ⟨fun i => gradedProduct (A i) (B i), ⟨D+E,
    fun i => gradedMultiplyArrays (A i) (B i), fun i => gradedMultiplyArrays_symmetric (A i) (B i),
    fun i => gradedMultiplyArrays_eval (A i) (B i)⟩, fun i => ?_⟩
  rw [← hA i, ← hB i]
  exact gradedProduct_eval_mul_ae (hS i) (hT i)

/-- Uniform degree and bounded norm allow approximate Wick expressions
to be multiplied by a further bounded primitive without losing convergence. -/
theorem UniformlyGraded.tendsto_mul_error {F F' G H H' : ∀ i : I, (ιs i → ℝ) →₂[std (ιs i)] ℝ}
    (hF : UniformlyGraded ιs F) (hF' : UniformlyGraded ιs F') (hG : UniformlyGraded ιs G)
    {l : Filter I}
    (h : Tendsto (fun i => ‖F i-F' i‖) l (𝓝 0))
    {C : ℝ} (hC : 0 ≤ C) (hB : ∀ᶠ i in l, ‖G i‖ ≤ C)
    (hH : ∀ i, (H i : (ιs i → ℝ) → ℝ) =ᵐ[std (ιs i)]
      fun x => (F i : (ιs i → ℝ) → ℝ) x * (G i : (ιs i → ℝ) → ℝ) x)
    (hH' : ∀ i, (H' i : (ιs i → ℝ) → ℝ) =ᵐ[std (ιs i)]
      fun x => (F' i : (ιs i → ℝ) → ℝ) x * (G i : (ιs i → ℝ) → ℝ) x) :
    Tendsto (fun i => ‖H i-H' i‖) l (𝓝 0) := by
  obtain ⟨D,A,_,hA⟩ := hF
  obtain ⟨D',A',_,hA'⟩ := hF'
  obtain ⟨E,B,hS,hEB⟩ := hG
  let P := fun i => gradePad (E := max D D') (A i)
  let P' := fun i => gradePad (E := max D D') (A' i)
  have hp (i : I) : gradedChaos (P i) = F i :=
    (gradePad_eval (le_max_left _ _) (A i)).trans (hA i)
  have hp' (i : I) : gradedChaos (P' i) = F' i :=
    (gradePad_eval (le_max_right _ _) (A' i)).trans (hA' i)
  have hP (i : I) : H i = gradedProduct (P i) (B i) := by
    apply Lp.ext
    refine (hH i).trans ?_
    rw [← hp i, ← hEB i]
    exact (gradedProduct_eval_mul_ae (gradePad_symm (A i)) (hS i)).symm
  have hP' (i : I) : H' i = gradedProduct (P' i) (B i) := by
    apply Lp.ext
    refine (hH' i).trans ?_
    rw [← hp' i, ← hEB i]
    exact (gradedProduct_eval_mul_ae (gradePad_symm (A' i)) (hS i)).symm
  simp_rw [hP,hP']
  exact tendsto_gradedProduct_sub_left P P' B
    (fun i => gradePad_symm (A i)) (fun i => gradePad_symm (A' i)) hS
    (by simpa only [hp,hp'] using h) hC (by simpa only [hEB] using hB)

end Varying
#print axioms UniformlyGraded.tendsto_mul_error
end Green17.SymmetricChaos
