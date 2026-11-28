module
public import Green17.GradedChaosStability

public section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace Green17.SymmetricChaos
open HermiteProduct

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem gradedChaos_coefficients_ae {D : ℕ}
    (A : (i : Fin D) → (Fin i.val → ι) → ℝ) :
    (gradedChaos A : (ι → ℝ) → ℝ) =ᵐ[std ι] fun x => ∑ i, chaos (A i) x := by
  unfold gradedChaos
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  exact (eventuallyEq_sum (fun _ _ => chaosL2_coefficients_ae _)).trans
    (Filter.Eventually.of_forall fun _ => Finset.sum_apply _ _ _)

@[expose] noncomputable def gradePad {D E : ℕ}
    (A : (i : Fin D) → (Fin i.val → ι) → ℝ) : (j : Fin E) → (Fin j.val → ι) → ℝ :=
  gradedCollectArray (fun i : Fin D => i.val) A

theorem gradePad_eval {D E : ℕ} (h : D≤E) (A : (i : Fin D) → (Fin i.val → ι) → ℝ) :
    gradedChaos (gradePad (E := E) A) = gradedChaos A :=
  gradedCollectArray_eval (D := E) (fun i : Fin D => i.val) A (fun i => i.isLt.trans_le h)

theorem gradePad_symm {D E : ℕ} (A : (i : Fin D) → (Fin i.val → ι) → ℝ) (j : Fin E) :
    Symmetric (gradePad A j) := symmetric_gradedCollectArray (fun i : Fin D => i.val) A j

theorem gradedChaos_addup {D : ℕ} (A B : (i : Fin D) → (Fin i.val → ι) → ℝ) :
    gradedChaos (fun i => A i+B i) = gradedChaos A+gradedChaos B := by
  simp only [gradedChaos, chaosL2_add_arrays, Finset.sum_add_distrib]

theorem gradedChaos_scale {D : ℕ} (a : ℝ) (A : (i : Fin D) → (Fin i.val → ι) → ℝ) :
    gradedChaos (fun i => a • A i) = a • gradedChaos A := by
  simp only [gradedChaos, chaosL2_smul_array, Finset.smul_sum]

section Varying
variable {I : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]

/-- A family stays in a uniformly bounded (but not fixed in advance) number
of Gaussian grades. The ambient dimension may vary with the family index. -/
@[expose] def UniformlyGraded
    (F : ∀ i : I, (ιs i → ℝ) →₂[std (ιs i)] ℝ) : Prop :=
  ∃ D : ℕ, ∃ A : (i : I) → (k : Fin D) → (Fin k.val → ιs i) → ℝ,
    (∀ i k, Symmetric (A i k)) ∧ ∀ i, gradedChaos (A i) = F i

theorem UniformlyGraded.single {d : ℕ} (A : ∀ i : I, (Fin d → ιs i) → ℝ) :
    UniformlyGraded ιs (fun i => chaosL2 (A i)) := by
  refine ⟨d+1, fun i => gradedCollectArray (fun _ : Unit => d) (fun _ => A i),
    (fun i k => symmetric_gradedCollectArray _ _ _), fun i => ?_⟩
  rw [gradedCollectArray_eval _ _ (fun _ => Nat.lt_succ_self _)]
  simp

theorem UniformlyGraded.zero : UniformlyGraded ιs (fun i => (0 : (ιs i → ℝ) →₂[std (ιs i)] ℝ)) := by
  refine ⟨0,fun _ j => Fin.elim0 j, (fun _ j => Fin.elim0 j), fun i => ?_⟩
  simp [gradedChaos]

theorem UniformlyGraded.add {F G : ∀ i : I, (ιs i → ℝ) →₂[std (ιs i)] ℝ}
    (hF : UniformlyGraded ιs F) (hG : UniformlyGraded ιs G) :
    UniformlyGraded ιs (fun i => F i+G i) := by
  obtain ⟨D,A,_,hA⟩ := hF
  obtain ⟨E,B,_,hB⟩ := hG
  let A' := fun i => gradePad (E := max D E) (A i)
  let B' := fun i => gradePad (E := max D E) (B i)
  refine ⟨max D E, fun i k => A' i k + B' i k, (fun i k => ?_), fun i => ?_⟩
  · intro x σ
    exact congrArg₂ (· + ·) (gradePad_symm (A i) k x σ) (gradePad_symm (B i) k x σ)
  · rw [gradedChaos_addup]
    change gradedChaos (gradePad (E := max D E) (A i)) +
      gradedChaos (gradePad (E := max D E) (B i)) = F i+G i
    rw [gradePad_eval (le_max_left _ _) (A i), gradePad_eval (le_max_right _ _) (B i), hA,hB]

theorem UniformlyGraded.smul {F : ∀ i : I, (ιs i → ℝ) →₂[std (ιs i)] ℝ}
    (a : I → ℝ) (hF : UniformlyGraded ιs F) :
    UniformlyGraded ιs (fun i => a i • F i) := by
  obtain ⟨D,A,hS,hA⟩ := hF
  refine ⟨D, fun i k => a i • A i k, (fun i k => ?_), fun i => ?_⟩
  · intro x σ
    change a i * A i k (x ∘ σ) = a i * A i k x
    rw [hS i k x σ]
  · rw [gradedChaos_scale,hA]

theorem UniformlyGraded.sub {F G : ∀ i : I, (ιs i → ℝ) →₂[std (ιs i)] ℝ}
    (hF : UniformlyGraded ιs F) (hG : UniformlyGraded ιs G) :
    UniformlyGraded ιs (fun i => F i-G i) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using
    (UniformlyGraded.add ιs hF (UniformlyGraded.smul ιs (fun _ => -1) hG))

theorem UniformlyGraded.finsetSum {S : Type*} (s : Finset S)
    (F : S → (i : I) → (ιs i → ℝ) →₂[std (ιs i)] ℝ)
    (hF : ∀ k ∈ s, UniformlyGraded ιs (F k)) :
    UniformlyGraded ιs (fun i => ∑ k ∈ s, F k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using UniformlyGraded.zero ιs
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    apply UniformlyGraded.add ιs (hF a (Finset.mem_insert_self _ _))
    exact ih (fun k hk => hF k (Finset.mem_insert_of_mem hk))

end Varying
#print axioms UniformlyGraded.finsetSum
end Green17.SymmetricChaos
