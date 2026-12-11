module
public import Green17.HilbertUltraOperators

/-! Vanishing of all limiting bilinear pairings implies vanishing
operator norm, using one bounded choice of witnessing unit vectors. -/
public section
open Filter
open scoped InnerProductSpace Topology
namespace Green17.HilbertUltra

variable {I : Type*} (E F : I → Type*)
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
variable [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]

theorem tendsto_opNorm_zero_of_pairings (U : Ultrafilter I)
    (T : ∀ i, E i →L[ℝ] F i) (C : ℝ) (hC : ∀ i, ‖T i‖ ≤ C)
    (h : ∀ (x : boundedFamilies E) (y : boundedFamilies F),
      Tendsto (fun i => ⟪T i (x.val i),y.val i⟫_ℝ) (U : Filter I) (𝓝 0)) :
    Tendsto (fun i => ‖T i‖) (U : Filter I) (𝓝 0) := by
  classical
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra hbad
  have hlarge := Ultrafilter.eventually_not.mpr hbad
  have hh : ∀ᶠ i in (U : Filter I), ε ≤ ‖T i‖ := hlarge.mono fun i hi =>
    not_lt.mp (by simpa [Real.dist_eq,abs_of_nonneg (norm_nonneg (T i))] using hi)
  have hx : ∀ i : I, ε ≤ ‖T i‖ → ∃ x : E i, ‖x‖ = 1 ∧ ε/2 < ‖T i x‖ := by
    intro i hi
    by_contra! hno
    have hle := ContinuousLinearMap.opNorm_le_of_unit_norm (f := T i) (by positivity : 0 ≤ ε/2) hno
    linarith
  let z (i : I) : E i := if hi : ε ≤ ‖T i‖ then (hx i hi).choose else 0
  have hzn (i : I) : ‖z i‖ ≤ 1 := by
    dsimp only [z]
    split
    · exact le_of_eq (hx i ‹ε ≤ ‖T i‖›).choose_spec.1
    · simp
  let x : boundedFamilies E := ⟨z,⟨1,hzn⟩⟩
  let y := mapFamily E F T C hC x
  have hy := h x y
  have hhy : Tendsto (fun i => ‖T i (x.val i)‖) (U : Filter I) (𝓝 0) := by
    have ht := Real.continuous_sqrt.continuousAt.tendsto.comp hy
    simpa only [Function.comp_def,show ∀ i, y.val i = T i (x.val i) from fun _ => rfl,
      real_inner_self_eq_norm_sq,Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_zero] using ht
  have hsmall : ∀ᶠ i in (U : Filter I), ‖T i (x.val i)‖ < ε/2 :=
    hhy.eventually_lt_const (by positivity)
  have hb : ∀ᶠ i in (U : Filter I), False := by
    filter_upwards [hh,hsmall] with i hi his
    have hg : ε/2 < ‖T i (x.val i)‖ := by
      change ε/2 < ‖T i (z i)‖
      rw [show z i = (hx i hi).choose by simp [z,hi]]
      exact (hx i hi).choose_spec.2
    exact (not_lt_of_ge his.le) hg
  obtain ⟨_,hf⟩ := hb.exists
  exact hf

#print axioms tendsto_opNorm_zero_of_pairings
end Green17.HilbertUltra
