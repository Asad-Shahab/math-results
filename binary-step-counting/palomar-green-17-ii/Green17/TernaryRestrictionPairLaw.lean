module
public import Green17.TernaryNoiseModes
public import Green17.BernoulliOverlapMonotone
public import Green17.HalfActionRestriction
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp

/-! Exact shared-exterior law for two restrictions after fair thinning. -/
public section
open scoped BigOperators
namespace Green17
namespace TernaryRestrictionPairLaw
open Classical

abbrev Letter := Fin 3
abbrev Source := Bool × Bool × (Letter × Letter)

@[expose] noncomputable def noiseKeep (ρ : ℝ) : ℝ := (1-ρ)/(1-ρ/2)

/-- Prior outside I the two letters are equal uniform; inside I they are
independent uniform. The fair coin thins I to J. -/
@[expose] noncomputable def sourceMass (ρ : ℝ) (a : Source) : ℝ :=
  bernoulliBitMass ρ a.1 * (1/2) *
    (if a.1 then ternaryNoiseWeight a.2.2.1 * ternaryNoiseWeight a.2.2.2
      else if a.2.2.1 = a.2.2.2 then ternaryNoiseWeight a.2.2.1 else 0)

@[expose] def outcome (a : Source) : Option (Letter × Letter) :=
  if a.1 && a.2.1 then none else some a.2.2

@[expose] noncomputable def exteriorPairMass (ρ : ℝ) (a : Letter × Letter) : ℝ :=
  ternaryNoiseWeight a.1 * ternaryNoiseKernel (noiseKeep ρ) a.1 a.2

@[expose] noncomputable def outcomeMass (ρ : ℝ) (a : Option (Letter × Letter)) : ℝ :=
  match a with
  | none => ρ/2
  | some xy => (1-ρ/2)*exteriorPairMass ρ xy

theorem noiseKeep_mem (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    0 < noiseKeep ρ ∧ noiseKeep ρ < 1 := by
  unfold noiseKeep
  have hden : 0 < 1-ρ/2 := by linarith
  exact ⟨div_pos (sub_pos.mpr hρ1) hden,(div_lt_one hden).mpr (by linarith)⟩

theorem ternaryNoiseKernel_total (θ : ℝ) (a : Letter) :
    (∑ b : Letter, ternaryNoiseKernel θ a b) = 1 := by
  fin_cases a <;> norm_num [Fin.sum_univ_three,ternaryNoiseKernel,ternaryNoiseWeight] <;> ring

theorem ternaryNoiseKernel_stationary (θ : ℝ) (b : Letter) :
    (∑ a : Letter, ternaryNoiseWeight a * ternaryNoiseKernel θ a b) = ternaryNoiseWeight b := by
  fin_cases b <;> norm_num [Fin.sum_univ_three,ternaryNoiseKernel,ternaryNoiseWeight] <;> ring

theorem exteriorPairMass_total (ρ : ℝ) : ∑ a, exteriorPairMass ρ a = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [exteriorPairMass, ← Finset.mul_sum,ternaryNoiseKernel_total,mul_one]
  norm_num [Fin.sum_univ_three,ternaryNoiseWeight]

theorem exteriorPairMass_nonneg (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (a : Letter × Letter) :
    0 ≤ exteriorPairMass ρ a := by
  have h := noiseKeep_mem ρ hρ hρ1
  unfold exteriorPairMass ternaryNoiseKernel
  refine mul_nonneg (by norm_num [ternaryNoiseWeight]) (add_nonneg ?_ ?_)
  · split <;> first | exact h.1.le | exact le_rfl
  · exact mul_nonneg (sub_nonneg.mpr h.2.le) (by norm_num [ternaryNoiseWeight])

/-- The missing-letter outcome has mass ρ/2. On the complement, the
first letter is uniform and the second is obtained by uniform resampling. -/
theorem source_pushforward (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (o : Option (Letter × Letter)) :
    (∑ a : Source, if outcome a = o then sourceMass ρ a else 0) = outcomeMass ρ o := by
  have hden : 2-ρ ≠ 0 := ne_of_gt (by linarith)
  simp only [Fintype.sum_prod_type]
  cases o with
  | none =>
    norm_num [outcome,sourceMass,outcomeMass,bernoulliBitMass,ternaryNoiseWeight,
      Fin.sum_univ_three]
    ring
  | some xy =>
    rcases xy with ⟨x,y⟩
    fin_cases x <;> fin_cases y <;>
      norm_num [outcome,sourceMass,outcomeMass,bernoulliBitMass,ternaryNoiseWeight,
        exteriorPairMass,noiseKeep,ternaryNoiseKernel,Fin.sum_univ_three] <;>
      field_simp [hden] <;> ring

/-- Exact law on words: coordinatewise pushing forward the original
retention/fair-coin/two-letter product yields the stated Option pair law. -/
theorem sourceWord_expectation {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (F : (I → Option (Letter × Letter)) → ℝ) :
    (∑ a : I → Source, (∏ i, sourceMass ρ (a i)) * F (fun i => outcome (a i))) =
      ∑ o : I → Option (Letter × Letter), (∏ i, outcomeMass ρ (o i)) * F o := by
  rw [productWord_sum_pushforward (fun _ : I => outcome) (fun _ => sourceMass ρ) F]
  simp only [source_pushforward ρ hρ hρ1]

/-- The product law on a retained mask and its exterior pair assignment.
The second component is the exact stationary noise law conditional on the mask. -/
theorem outcomeWord_factor {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : ℝ) (b : BernoulliRestriction I (Letter × Letter)) :
    (∏ i, outcomeMass ρ (restrictionAsOption b i)) =
      bernoulliWordMass (ρ/2) b.1 * ∏ i : {i : I // ¬b.1 i = true}, exteriorPairMass ρ (b.2 i) := by
  let w : I → Letter × Letter → ℝ := fun _ => exteriorPairMass ρ
  have h (i : I) (o : Option (Letter × Letter)) :
      outcomeMass ρ o = halfOutputMass (w i) (ρ/2) o := by cases o <;> rfl
  calc
    _ = ∏ i, halfOutputMass (w i) (ρ/2) (restrictionAsOption b i) :=
      Finset.prod_congr rfl fun i _ => h i _
    _ = bernoulliRestrictionMass (ρ/2) w b := halfOutputMass_restrictionAsOption w (ρ/2) b
    _ = _ := rfl

theorem sourceWord_conditional_expectation {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (F : BernoulliRestriction I (Letter × Letter) → ℝ) :
    (∑ a : I → Source, (∏ i, sourceMass ρ (a i)) *
      F (optionAsRestriction (fun i => outcome (a i)))) =
      ∑ b : BernoulliRestriction I (Letter × Letter), bernoulliWordMass (ρ/2) b.1 *
        (∏ i : {i : I // ¬b.1 i = true}, exteriorPairMass ρ (b.2 i)) * F b := by
  rw [sourceWord_expectation ρ hρ hρ1 (fun o => F (optionAsRestriction o))]
  apply Fintype.sum_equiv (optionRestrictionEquiv I (Letter × Letter))
  intro o
  rw [← outcomeWord_factor]
  change _ = (∏ i, outcomeMass ρ (restrictionAsOption (optionAsRestriction o) i)) *
    F (optionAsRestriction o)
  rw [restrictionAsOption_optionAsRestriction]


/-- Split the pair word on the exterior into two individual words. -/
@[expose] def exteriorWordsEquiv (I : Type*) (m : I → Bool) :
    (({i : I // ¬m i = true} → Letter) × ({i : I // ¬m i = true} → Letter)) ≃
      ({i : I // ¬m i = true} → Letter × Letter) where
  toFun xy i := (xy.1 i,xy.2 i)
  invFun xy := (fun i => (xy i).1,fun i => (xy i).2)
  left_inv _ := rfl
  right_inv _ := funext fun _ => Prod.eta _

theorem sourceWord_split_expectation {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (F : BernoulliRestriction I (Letter × Letter) → ℝ) :
    (∑ a : I → Source, (∏ i, sourceMass ρ (a i)) *
      F (optionAsRestriction (fun i => outcome (a i)))) =
      ∑ m : I → Bool, bernoulliWordMass (ρ/2) m *
        ∑ x : {i : I // ¬m i = true} → Letter, ∑ y : {i : I // ¬m i = true} → Letter,
          ((∏ i, ternaryNoiseWeight (x i)) *
            ∏ i, ternaryNoiseKernel (noiseKeep ρ) (x i) (y i)) *
            F ⟨m,fun i => (x i,y i)⟩ := by
  rw [sourceWord_conditional_expectation ρ hρ hρ1,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro m _
  conv_lhs => simp only [mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  rw [← Fintype.sum_prod_type
    (fun xy : ({i : I // ¬m i = true} → Letter) × ({i : I // ¬m i = true} → Letter) =>
      ((∏ i, ternaryNoiseWeight (xy.1 i)) *
        ∏ i, ternaryNoiseKernel (noiseKeep ρ) (xy.1 i) (xy.2 i)) *
        F ⟨m,fun i => (xy.1 i,xy.2 i)⟩)]
  symm
  apply Fintype.sum_equiv (exteriorWordsEquiv I m)
  intro b
  simp only [exteriorWordsEquiv,Equiv.coe_fn_mk,exteriorPairMass,Finset.prod_mul_distrib]

end TernaryRestrictionPairLaw
end Green17
