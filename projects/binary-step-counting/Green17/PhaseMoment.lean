module

public import Green17.LocalDeficit

/-! The finite-product Fourier moment and its exact kernel-phase dichotomy. -/

public section

open Filter
open scoped BigOperators Topology

namespace Green17

/-- The mixed character moment written as a sum over the finite product of its atoms. -/
@[expose] noncomputable def phaseProductMoment {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    {N : ℕ → ℕ} (a : ι → ScalarPhaseArray N) (n : ℕ) : ℂ :=
  ∑ xs ∈ Fintype.piFinset (fun _ : Fin (N n) => s),
    ∏ i, (w (xs i) : ℂ) * (AddCircle.toCircle (a (xs i) n i) : ℂ)

/-- Independent coordinate weights factor the phase moment into one-site means. -/
theorem phaseProductMoment_eq_prod {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    {N : ℕ → ℕ} (a : ι → ScalarPhaseArray N) (n : ℕ) :
    phaseProductMoment s w a n =
      ∏ i : Fin (N n), ∑ x ∈ s, (w x : ℂ) * (AddCircle.toCircle (a x n i) : ℂ) := by
  unfold phaseProductMoment
  exact Finset.sum_prod_piFinset s (fun (i : Fin (N n)) x =>
    (w x : ℂ) * (AddCircle.toCircle (a x n i) : ℂ))

/-- For phases in the retraction kernel there are exactly two alternatives:
a true resonance gives moment one at every stage; otherwise the full product
moment tends to zero along the ultrafilter. -/
theorem kernel_phase_moment_dichotomy {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (w : ι → ℝ) (hw : ∀ x ∈ s, 0 < w x)
    (hs : ∑ x ∈ s, w x = 1) {N : ℕ → ℕ} (U : Ultrafilter ℕ)
    (r : ScalarPhaseArray N →+ boundedPhaseSubgroup N U)
    (hr : r.comp (boundedPhaseSubgroup N U).subtype =
      AddMonoidHom.id (boundedPhaseSubgroup N U))
    (a : ι → ScalarPhaseArray N) {o : ι} (ho : o ∈ s) (hanchor : a o = 0)
    (hk : ∀ x ∈ s, a x ∈ r.ker) :
    ((∀ x ∈ s, a x = 0) → ∀ n, phaseProductMoment s w a n = 1) ∧
      ((∃ x ∈ s, a x ≠ 0) → Tendsto (phaseProductMoment s w a) (U : Filter ℕ) (𝓝 0)) := by
  constructor
  · intro hall n
    rw [phaseProductMoment_eq_prod]
    apply Finset.prod_eq_one
    intro i _
    calc
      _ = ∑ x ∈ s, (w x : ℂ) := by
        apply Finset.sum_congr rfl
        intro x hx
        simp [hall x hx]
      _ = 1 := by exact_mod_cast hs
  · rintro ⟨j, hj, hne⟩
    have hescape : a j ∉ boundedPhaseSubgroup N U :=
      fun hm => hne (phase_relation_eq_zero r hr hm (hk j hj))
    have hv := anchored_phase_product_vanishes s w (fun x hx => (hw x hx).le) hs U a ho hj
      (hw o ho) (hw j hj) hanchor hescape
    have heq : phaseProductMoment s w a = fun n =>
        ∏ i : Fin (N n), ∑ x ∈ s, (w x : ℂ) * (AddCircle.toCircle (a x n i) : ℂ) :=
      funext (phaseProductMoment_eq_prod s w a)
    rw [heq]
    exact hv

end Green17
