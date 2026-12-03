module
public import Green17.FairPhaseFill
public import Green17.GaussianSmoothingError

/-! Qualitative dimension-free L²-product to unit-product upgrade. -/
public section
open scoped BigOperators NNReal
namespace Green17

/-- One explicit dimension-free threshold for the Gaussian smoothing argument. -/
@[expose] noncomputable def gaussianProductUpgradeBound (δ : ℝ) : ℝ :=
  δ / (4 * Real.exp (1 / (4 * (δ / (4 * (2 * Real.log (8/δ))^2)))))

theorem gaussianProductUpgradeBound_pos {δ : ℝ} (hδ : 0 < δ) :
    0 < gaussianProductUpgradeBound δ := by
  unfold gaussianProductUpgradeBound
  positivity

private noncomputable def phasePol (z : ℂ) : ℂ := if z = 0 then 1 else z / (‖z‖ : ℂ)

private theorem phasePol_norm (z : ℂ) : ‖phasePol z‖ = 1 := by
  classical
  unfold phasePol
  by_cases h : z = 0
  · simp [h]
  · rw [ite_eq_right h, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr h)]

private theorem phasePol_mul_norm (z : ℂ) : phasePol z * (‖z‖ : ℂ) = z := by
  classical
  unfold phasePol
  by_cases h : z = 0
  · simp [h]
  · rw [ite_eq_right h, div_mul_cancel₀ _ (by exact_mod_cast (norm_ne_zero_iff.mpr h))]

/-- A product whose individual factors have weighted L² energy at most one
can be replaced by a coordinatewise unit phase product with an explicit,
dimension-free correlation, assuming a fourth-moment bound for the test. -/
theorem gaussianUnitProductUpgrade {I S : Type*}
    [Fintype I] [Fintype S] [DecidableEq I]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (P : I → S → ℂ)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hw : ∀ i a, 0 ≤ w i a) (hw1 : ∀ i, ∑ a, w i a = 1)
    (hf : ∑ x : I → S, (∏ i, w i (x i)) * ‖f x‖^4 ≤ 1)
    (hP : ∀ i, ∑ a, w i a * ‖P i a‖^2 ≤ 1)
    (h : δ ≤ ‖phaseProductTest (fun x => ((∏ i, w i (x i) : ℝ) : ℂ) * f x) P‖) :
    ∃ q : I → S → ℂ, (∀ i a, ‖q i a‖ = 1) ∧
      gaussianProductUpgradeBound δ ≤
        ‖phaseProductTest (fun x => ((∏ i, w i (x i) : ℝ) : ℂ) * f x) q‖ := by
  classical
  let p (x : I → S) := ∏ i, w i (x i)
  let r (i : I) (a : S) := ‖P i a‖
  let u (i : I) (a : S) := phasePol (P i a)
  let R (x : I → S) := ∏ i, r i (x i)
  let F (x : I → S) := f x * ∏ i, u i (x i)
  let D := 2 * Real.log (8/δ)
  let eta := δ / (4 * D^2)
  have hD : 0 < D := by
    dsimp [D]
    exact mul_pos (by norm_num) (Real.log_pos ((lt_div_iff₀ hδ).2 (by linarith)))
  have heta : 0 < eta := by dsimp [eta]; positivity
  let η : ℝ≥0 := ⟨eta,heta.le⟩
  have hp (x : I → S) : 0 ≤ p x := Finset.prod_nonneg fun i _ => hw i _
  have hp1 : ∑ x, p x = 1 := by
    dsimp [p]
    have he := Finset.prod_univ_sum (fun _ : I => (Finset.univ : Finset S)) w
    simpa [hw1] using he.symm
  have hr (x : I → S) : 0 ≤ R x := Finset.prod_nonneg fun i _ => norm_nonneg _
  have hF (x : I → S) : ‖F x‖ = ‖f x‖ := by
    simp [F,u,norm_prod,phasePol_norm]
  have hF4 : ∑ x, p x * ‖F x‖^4 ≤ 1 := by simpa only [hF] using hf
  have hR2 : ∑ x, p x * (R x)^2 ≤ 1 := by
    have hpoint (x : I → S) : p x * (R x)^2 = ∏ i, w i (x i) * ‖P i (x i)‖^2 := by
      simp only [p,R,r,Finset.prod_pow,Finset.prod_mul_distrib]
    simp only [hpoint]
    have he := Finset.prod_univ_sum (fun _ : I => (Finset.univ : Finset S))
      (fun i a => w i a * ‖P i a‖^2)
    simp only [Fintype.piFinset_univ] at he
    rw [← he]
    exact Finset.prod_le_one₀ (fun i _ => Finset.sum_nonneg fun a _ => mul_nonneg (hw i a) (sq_nonneg _))
      (fun i _ => hP i)
  have hpolar (x : I → S) : (p x : ℂ) * F x * (R x : ℂ) =
      ((p x : ℝ) : ℂ) * f x * ∏ i, P i (x i) := by
    change (p x : ℂ) * (f x * ∏ i, u i (x i)) * ((∏ i, r i (x i) : ℝ) : ℂ) = _
    have hh : (∏ i, u i (x i)) * ((∏ i, r i (x i) : ℝ) : ℂ) = ∏ i, P i (x i) := by
      rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun i _ => phasePol_mul_norm _)
    simp only [mul_assoc, hh]
  have hbig : δ ≤ ‖∑ x, (p x : ℂ) * F x * (R x : ℂ)‖ := by
    simpa only [hpolar, phaseProductTest, p] using h
  have herr := finite_logGaussian_smoothing_error p R F δ hδ hδ1 hp hp1 hr hR2 hF4
  let sm := ∑ x, (p x : ℂ) * F x * (R x : ℂ) *
    (Real.exp (-eta*(Real.log (R x))^2) : ℂ)
  have hsm : δ/2 ≤ ‖sm‖ := by
    have htri := norm_add_le ((∑ x, (p x : ℂ) * F x * (R x : ℂ)) - sm) sm
    rw [sub_add_cancel] at htri
    change ‖(∑ x, (p x : ℂ) * F x * (R x : ℂ)) - sm‖ ≤ δ/2 at herr
    linarith
  let c (x : I → S) := if 0 < R x then (p x : ℂ) * F x else 0
  have hrewrite : (∑ x, c x *
    ((Real.exp (Real.log (R x)) * Real.exp (-(η : ℝ)*(Real.log (R x))^2) : ℝ) : ℂ)) = sm := by
    unfold sm
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : 0 < R x
    · simp only [c,ite_eq_left hx,Real.exp_log hx,Complex.ofReal_mul]
      change (p x : ℂ) * F x * ((R x : ℂ) * (Real.exp (-eta*(Real.log (R x))^2) : ℂ)) =
        (p x : ℂ) * F x * (R x : ℂ) * _
      ring
    · have hz : R x = 0 := le_antisymm (le_of_not_gt hx) (hr x)
      simp [c,hz]
  have hK : 0 < Real.exp (1/(4*(η : ℝ))) := Real.exp_pos _
  have hbound : gaussianProductUpgradeBound δ * Real.exp (1/(4*(η : ℝ))) = δ/4 := by
    change (δ / (4 * Real.exp (1/(4*eta)))) * Real.exp (1/(4*eta)) = δ/4
    field_simp [hK.ne']
  obtain ⟨θ,hθ⟩ := exists_frequency_of_logGaussian_gt η heta c (fun x => Real.log (R x))
    (gaussianProductUpgradeBound δ) (by rw [hbound,hrewrite]; linarith)
  let g (i : I) (a : S) := if 0 < r i a then u i a * smoothPhase (Real.log (r i a)) θ else 0
  have hg (i : I) (a : S) : g i a = 0 ∨ ‖g i a‖ = 1 := by
    unfold g
    split
    · right; simp [u,phasePol_norm,smoothPhase_norm]
    · exact Or.inl rfl
  have htest : phaseProductTest (fun x => (p x : ℂ) * f x) g =
      ∑ x, c x * smoothPhase (Real.log (R x)) θ := by
    unfold phaseProductTest
    apply Finset.sum_congr rfl
    intro x _
    change (p x : ℂ) * f x *
      (∏ i, if 0 < r i (x i) then u i (x i) * smoothPhase (Real.log (r i (x i))) θ else 0) = _
    rw [prod_logGaussianPhase (fun i => r i (x i)) (fun i => u i (x i)) (fun _ => norm_nonneg _) θ]
    change (p x : ℂ) * f x *
      (if 0 < R x then (∏ i, u i (x i)) * smoothPhase (Real.log (R x)) θ else 0) = _
    by_cases hx : 0 < R x
    · simp only [c,ite_eq_left hx,F]
      ring
    · simp [c,hx]
  obtain ⟨q,hq,_,hql⟩ := phaseProductTest_fill_zeros (fun x => (p x : ℂ) * f x) g hg
  rw [htest] at hql
  exact ⟨q,hq,hθ.le.trans hql⟩

end Green17

#print axioms Green17.gaussianProductUpgradeBound_pos
#print axioms Green17.gaussianUnitProductUpgrade
