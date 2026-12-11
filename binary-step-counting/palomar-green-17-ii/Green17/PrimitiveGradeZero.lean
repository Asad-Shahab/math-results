module
public import Green17.PrimitiveFiniteApproximation

public section
open Filter MeasureTheory WithLp
open scoped Topology
namespace Green17.SymmetricChaos
open HermiteProduct

variable (U : Ultrafilter ℕ) (ιn : ℕ → Type*) [∀ i, Fintype (ιn i)] [∀ i, DecidableEq (ιn i)]

noncomputable def PrimitiveFiniteForm.const (c : ℝ) : PrimitiveFiniteForm U ιn :=
  { PrimitiveFiniteForm.zero U ιn with terms := [(c,[])] }

theorem PrimitiveFiniteForm.const_physical (c : ℝ) (i : ℕ) :
    ((PrimitiveFiniteForm.const U ιn c).physical U ιn i : (ιn i → ℝ) → ℝ)
      =ᵐ[std (ιn i)] fun _ => c := by
  let W := canonicalListWickL2 (fun j : Fin 0 => Fin.elim0 j)
    (fun j : Fin 0 => (Fin.elim0 j : (Fin (Fin.elim0 j : ℕ) → ιn i) → ℝ)) []
  have hW : (W : (ιn i → ℝ) → ℝ) =ᵐ[std (ιn i)] fun _ => 1 :=
    canonicalListWick_nil_ae _ _ _
  have he : (PrimitiveFiniteForm.const U ιn c).physical U ιn i = c • W := by
    unfold PrimitiveFiniteForm.physical PrimitiveFiniteForm.const
    rw [canonicalWickLinear]
    simp only [canonicalWickLinear,add_zero]
    congr 2
    funext j
    exact Fin.elim0 j
  rw [he]
  filter_upwards [Lp.coeFn_smul c W,hW] with x hx h1
  rw [hx]
  change c * W x = c
  rw [h1,mul_one]

theorem gradeZero_norm_eq (i : ℕ) (A : symmetricGrade (ι := ιn i) 0) :
    ‖A‖ = ‖A.val.ofLp (fun j => Fin.elim0 j)‖ := by
  change ‖A.val‖ = _
  rw [← show toLp 2 A.val.ofLp = A.val from rfl, ← wordNorm_eq_toLp_norm]
  unfold wordNorm
  simp only [Fintype.sum_unique]
  rw [Real.sqrt_sq_eq_abs,Real.norm_eq_abs]
  congr 1

theorem exists_primitiveForm_approx_gradeZero (A : GradeFamilies ιn 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ F : PrimitiveFiniteForm U ιn, ∀ᶠ i in (U : Filter ℕ),
      dist (F.physical U ιn i) (gradeChaos ιn 0 i (A.val i)) ≤ ε := by
  let y (i : ℕ) := (A.val i).val.ofLp (fun j => Fin.elim0 j)
  obtain ⟨R,hR⟩ := A.property
  have hbound : ∃ R : ℝ, ∀ᶠ i in (U : Filter ℕ), ‖y i‖ ≤ R :=
    ⟨R,Eventually.of_forall fun i => (gradeZero_norm_eq ιn i (A.val i)).symm.le.trans (hR i)⟩
  obtain ⟨c,hc⟩ := HilbertUltra.exists_bounded_real_ultralimit U y hbound
  refine ⟨PrimitiveFiniteForm.const U ιn c,?_⟩
  filter_upwards [Metric.tendsto_nhds.1 hc ε hε] with i hi
  let B : symmetricGrade (ι := ιn i) 0 := ⟨toLp 2 (fun _ => c),fun _ _ => rfl⟩
  have hb : (PrimitiveFiniteForm.const U ιn c).physical U ιn i = gradeChaos ιn 0 i B := by
    apply Lp.ext
    exact (PrimitiveFiniteForm.const_physical U ιn c i).trans (chaosL2_zero_const c).symm
  rw [hb]
  refine (gradeChaos_dist_le ιn 0 i B (A.val i)).trans ?_
  rw [Nat.factorial_zero,Nat.cast_one,Real.sqrt_one,one_mul,dist_eq_norm,gradeZero_norm_eq]
  change ‖c - y i‖ ≤ ε
  have := hi.le
  rw [dist_comm,dist_eq_norm] at this
  exact this

#print axioms exists_primitiveForm_approx_gradeZero
end Green17.SymmetricChaos
