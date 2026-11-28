module
public import Green17.TernaryLatentRestrictionLaw

/-! An abstract conditional event bound for the latent restriction law. -/
public section
open scoped BigOperators
namespace Green17.TernaryRestrictionPairLaw
open Classical

@[expose] noncomputable def uniformWord {I : Type*} [Fintype I] (z : I → Letter) : ℝ :=
  ∏ i, ternaryNoiseWeight (z i)

theorem uniformWord_nonneg {I : Type*} [Fintype I] (z : I → Letter) :
    0 ≤ uniformWord z := Finset.prod_nonneg fun i _ => by norm_num [ternaryNoiseWeight]

theorem uniformWord_total (I : Type*) [Fintype I] [DecidableEq I] : ∑ z : I → Letter, uniformWord z = 1 := by
  unfold uniformWord
  rw [← Fintype.prod_sum (fun _ : I => ternaryNoiseWeight)]
  simp [ternaryNoiseWeight]

theorem uniformWord_restrict {I : Type*} [Fintype I] [DecidableEq I] (r : I → Prop) [DecidablePred r]
    (F : ({i : I // r i} → Letter) → ℝ) :
    (∑ w : I → Letter, uniformWord w * F (fun i => w i.val)) =
      ∑ w : {i : I // r i} → Letter, uniformWord w * F w := by
  let e := Equiv.piEquivPiSubtypeProd r (fun _ => Letter)
  calc
    _ = ∑ ab : ({i : I // r i} → Letter) × ({i : I // ¬r i} → Letter),
        (uniformWord ab.1 * uniformWord ab.2) * F ab.1 := by
      apply Fintype.sum_equiv e
      intro w
      change uniformWord w * F _ = (uniformWord (fun i : {i : I // r i} => w i.val) *
        uniformWord (fun i : {i : I // ¬r i} => w i.val)) * F _
      rw [show uniformWord w = uniformWord (fun i : {i : I // r i} => w i.val) *
        uniformWord (fun i : {i : I // ¬r i} => w i.val) from
        (Fintype.prod_subtype_mul_prod_subtype r (fun i => ternaryNoiseWeight (w i))).symm]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      simp only [mul_right_comm (uniformWord a)]
      rw [← Finset.mul_sum, uniformWord_total {i : I // ¬r i}, mul_one]

theorem fairCoinWord_total {I : Type*} [Fintype I] [DecidableEq I] :
    (∑ _c : I → Bool, (1/2 : ℝ) ^ Fintype.card I) = 1 := by
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_bool]
  push_cast
  rw [← mul_pow]
  norm_num

section
variable {I : Type*} [Fintype I] [DecidableEq I]

@[expose] def childMask (p c : I → Bool) : I → Bool := fun i => p i && c i

abbrev OldExterior (p : I → Bool) := {i : I // ¬p i = true} → Letter
abbrev ChildFill (p c : I → Bool) :=
  {i : {j : I // p j = true} // ¬childMask p c i.val = true} → Letter

@[expose] def childPair (p c : I → Bool) (z : OldExterior p) (x y : ChildFill p c) :
    BernoulliRestriction I (Letter × Letter) :=
  ⟨childMask p c,fun i =>
    (maskComposeOutside (fun i => p i = true) (fun i => childMask p c i = true) z x i,
     maskComposeOutside (fun i => p i = true) (fun i => childMask p c i = true) z y i)⟩

/-- Integrating out the unused entries of a fresh full extension leaves uniform
letters precisely on the parent positions that did not survive thinning. -/
theorem uniformWord_childFill {p c : I → Bool} (F : ChildFill p c → ℝ) :
    (∑ w : I → Letter, uniformWord w * F (fun i => w i.val.val)) =
      ∑ w : ChildFill p c, uniformWord w * F w := by
  refine (uniformWord_restrict (fun i => p i = true)
    (fun w => F (fun i => w i.val))).trans ?_
  exact uniformWord_restrict (fun i : {j : I // p j = true} => ¬childMask p c i.val = true) F

theorem uniformWord_childFill_two {p c : I → Bool} (F : ChildFill p c → ChildFill p c → ℝ) :
    (∑ x : I → Letter, uniformWord x * ∑ y : I → Letter, uniformWord y *
      F (fun i => x i.val.val) (fun i => y i.val.val)) =
        ∑ x : ChildFill p c, uniformWord x * ∑ y : ChildFill p c, uniformWord y * F x y := by
  let G (x : ChildFill p c) := ∑ y : I → Letter, uniformWord y * F x (fun i => y i.val.val)
  change (∑ x : I → Letter, uniformWord x * G (fun i => x i.val.val)) = _
  rw [uniformWord_childFill (p := p) (c := c) G]
  apply Finset.sum_congr rfl
  intro x _
  exact congrArg (uniformWord x * ·) (uniformWord_childFill (p := p) (c := c) (F x))

set_option maxHeartbeats 1000000 in
/-- Integrating old background and both fresh extensions, only used letters enter
the nested child pair. -/
theorem latentWord_dependent_expectation (ρ : ℝ)
    (F : BernoulliRestriction I (Letter × Letter) → ℝ) :
    (∑ p : I → Bool, bernoulliWordMass ρ p *
      ∑ c : I → Bool, (1/2 : ℝ)^Fintype.card I *
        ∑ z : OldExterior p, uniformWord z *
          ∑ x : ChildFill p c, uniformWord x *
            ∑ y : ChildFill p c, uniformWord y * F (childPair p c z x y)) =
      ∑ a : I → Source, (∏ i, sourceMass ρ (a i)) *
        F (optionAsRestriction (fun i => outcome (a i))) := by
  rw [← latentWord_independent_expectation]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  let W := bernoulliWordMass ρ p * (1/2 : ℝ)^Fintype.card I
  rw [← mul_assoc]
  change W * _ = _
  have hev (z : OldExterior p) := (uniformWord_childFill_two (p := p) (c := c)
    (fun x y => F (childPair p c z x y))).symm
  simp only [hev]
  let H (z : OldExterior p) := ∑ x : I → Letter, uniformWord x * ∑ y : I → Letter, uniformWord y *
        F (childPair p c z (fun i => x i.val.val) (fun i => y i.val.val))
  change W * (∑ z : OldExterior p, uniformWord z * H z) = _
  rw [← uniformWord_restrict (fun i => ¬p i = true) H]
  simp only [H, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [show childPair p c (fun i => z i.val) (fun i => x i.val.val)
      (fun i => y i.val.val) = _ from (latentWord_section_compose p c z x y).symm]
  simp only [W,uniformWord]
  ring

/-- An event holding with mass at least k on fresh fills of every child of a good
parent restriction has joint mass at least k times the good-parent mass. -/
theorem latentWord_event_lower (ρ k : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (G : ∀ p : I → Bool, OldExterior p → Prop)
    (E : BernoulliRestriction I (Letter × Letter) → Prop)
    (h : ∀ p c z, G p z → k ≤ ∑ x : ChildFill p c, uniformWord x *
      ∑ y : ChildFill p c, uniformWord y * (if E (childPair p c z x y) then 1 else 0)) :
    k * (∑ p : I → Bool, bernoulliWordMass ρ p *
      ∑ z : OldExterior p, uniformWord z * (if G p z then 1 else 0)) ≤
      ∑ a : I → Source, (∏ i, sourceMass ρ (a i)) *
        (if E (optionAsRestriction (fun i => outcome (a i))) then 1 else 0) := by
  change _ ≤ ∑ a : I → Source, (∏ i, sourceMass ρ (a i)) *
    (fun b => if E b then (1 : ℝ) else 0) (optionAsRestriction (fun i => outcome (a i)))
  rw [← latentWord_dependent_expectation ρ (fun b => if E b then (1 : ℝ) else 0)]
  let A (p : I → Bool) := ∑ z : OldExterior p, uniformWord z * (if G p z then (1 : ℝ) else 0)
  change k * (∑ p : I → Bool, bernoulliWordMass ρ p * A p) ≤ _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg (fun i _ => by
    cases hi : p i <;> simp [bernoulliBitMass,hρ,sub_nonneg.mpr hρ1]))
  calc
    k * A p = ∑ _c : I → Bool, (1/2 : ℝ)^Fintype.card I * (k * A p) := by
      rw [← Finset.sum_mul, fairCoinWord_total, one_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro c _
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [show k * A p = ∑ z : OldExterior p, uniformWord z *
          (k * (if G p z then (1 : ℝ) else 0)) by
        simp only [A,Finset.mul_sum,mul_left_comm k]]
      apply Finset.sum_le_sum
      intro z _
      apply mul_le_mul_of_nonneg_left _ (uniformWord_nonneg z)
      by_cases hz : G p z
      · simpa only [hz,ite_true,mul_one] using h p c z hz
      · simp only [hz,ite_false,mul_zero]
        exact Finset.sum_nonneg fun x _ => mul_nonneg (uniformWord_nonneg x)
          (Finset.sum_nonneg fun y _ => mul_nonneg (uniformWord_nonneg y) (by split <;> norm_num))

#print axioms latentWord_event_lower
#print axioms latentWord_dependent_expectation
end
end Green17.TernaryRestrictionPairLaw
