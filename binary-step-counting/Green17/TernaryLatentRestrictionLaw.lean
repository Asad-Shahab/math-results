module
public import Green17.TernaryRestrictionPairLaw
public import Green17.ProductOverlapNested

/-! Sample the background and the two fresh extensions as independent full words. -/
public section
open scoped BigOperators
namespace Green17.TernaryRestrictionPairLaw
open Classical

abbrev Latent := Bool × Bool × (Letter × Letter × Letter)

@[expose] def latentSource (a : Latent) : Source :=
  (a.1, a.2.1, if a.1 then a.2.2.2 else (a.2.2.1, a.2.2.1))

@[expose] noncomputable def latentMass (ρ : ℝ) (a : Latent) : ℝ :=
  bernoulliBitMass ρ a.1 * (1/2) *
    (ternaryNoiseWeight a.2.2.1 *
      (ternaryNoiseWeight a.2.2.2.1 * ternaryNoiseWeight a.2.2.2.2))

set_option maxHeartbeats 3000000 in
theorem latentSource_pushforward (ρ : ℝ) (o : Source) :
    (∑ a, if latentSource a = o then latentMass ρ a else 0) = sourceMass ρ o := by
  obtain ⟨b,c,x,y⟩ := o
  cases b <;> cases c <;> fin_cases x <;> fin_cases y <;>
    norm_num [Fintype.sum_prod_type,Fin.sum_univ_three,latentMass,latentSource,sourceMass,
      ternaryNoiseWeight,bernoulliBitMass, Prod.mk.injEq] <;> ring

/-- The exact independent-background/independent-fills construction has the same law
as the paired source (and therefore the same conditional exterior noise law). -/
theorem latentWord_expectation {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : ℝ) (F : BernoulliRestriction I (Letter × Letter) → ℝ) :
    (∑ a : I → Latent, (∏ i, latentMass ρ (a i)) *
      F (optionAsRestriction (fun i => outcome (latentSource (a i))))) =
      ∑ a : I → Source, (∏ i, sourceMass ρ (a i)) *
        F (optionAsRestriction (fun i => outcome (a i))) := by
  rw [productWord_sum_pushforward (fun _ : I => latentSource) (fun _ => latentMass ρ)
    (fun a : I → Source => F (optionAsRestriction (fun i => outcome (a i))))]
  simp only [latentSource_pushforward]

abbrev LatentWords (I : Type*) :=
  (I → Bool) × (I → Bool) × ((I → Letter) × (I → Letter) × (I → Letter))

@[expose] def latentWordsEquiv (I : Type*) : LatentWords I ≃ (I → Latent) where
  toFun a i := (a.1 i,a.2.1 i,a.2.2.1 i,a.2.2.2.1 i,a.2.2.2.2 i)
  invFun a := (fun i => (a i).1,fun i => (a i).2.1,fun i => (a i).2.2.1,
    fun i => (a i).2.2.2.1,fun i => (a i).2.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Factorization over parent mask, fair thinning, old exterior background, and
two independent fill words. Words outside the coordinates where they are used
are sampled anyway; they integrate to one. -/
theorem latentWord_independent_expectation {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : ℝ) (F : BernoulliRestriction I (Letter × Letter) → ℝ) :
    (∑ p : I → Bool, ∑ c : I → Bool, ∑ z : I → Letter, ∑ x : I → Letter, ∑ y : I → Letter,
      (bernoulliWordMass ρ p * (1/2 : ℝ) ^ Fintype.card I *
        ((∏ i, ternaryNoiseWeight (z i)) *
          ((∏ i, ternaryNoiseWeight (x i)) * (∏ i, ternaryNoiseWeight (y i))))) *
        F (optionAsRestriction (fun i => if p i && c i then none
          else some (if p i then (x i,y i) else (z i,z i))))) =
      ∑ a : I → Source, (∏ i, sourceMass ρ (a i)) *
        F (optionAsRestriction (fun i => outcome (a i))) := by
  rw [← latentWord_expectation]
  let G : LatentWords I → ℝ := fun a =>
    (bernoulliWordMass ρ a.1 * (1/2 : ℝ) ^ Fintype.card I *
      ((∏ i, ternaryNoiseWeight (a.2.2.1 i)) *
        ((∏ i, ternaryNoiseWeight (a.2.2.2.1 i)) * (∏ i, ternaryNoiseWeight (a.2.2.2.2 i))))) *
      F (optionAsRestriction (fun i => if a.1 i && a.2.1 i then none
        else some (if a.1 i then (a.2.2.2.1 i,a.2.2.2.2 i) else (a.2.2.1 i,a.2.2.1 i))))
  calc
    _ = ∑ a, G a := by simp only [G, LatentWords, Fintype.sum_prod_type]
    _ = _ := by
      apply Fintype.sum_equiv (latentWordsEquiv I)
      intro a
      simp only [G,latentWordsEquiv, Equiv.coe_fn_mk, outcome,latentSource,
        latentMass,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,bernoulliWordMass]; rfl

/-- The two exterior outcomes are exactly the compositions used by nested section
persistence, after restricting the latent full words to relevant coordinates. -/
theorem latentWord_section_compose {I : Type*} (p c : I → Bool)
    (z x y : I → Letter) :
    let m : I → Bool := fun i => p i && c i
    let X := maskComposeOutside (fun i => p i = true) (fun i => m i = true)
      (fun i => z i.val) (fun i => x i.val.val)
    let Y := maskComposeOutside (fun i => p i = true) (fun i => m i = true)
      (fun i => z i.val) (fun i => y i.val.val)
    optionAsRestriction (fun i => if p i && c i then none
      else some (if p i then (x i,y i) else (z i,z i))) = ⟨m,fun i => (X i,Y i)⟩ := by
  dsimp only
  apply (optionRestrictionEquiv I (Letter × Letter)).symm.injective
  change restrictionAsOption (optionAsRestriction _) = restrictionAsOption _
  rw [restrictionAsOption_optionAsRestriction]
  funext i
  cases hp : p i <;> cases hc : c i <;> simp [hp,hc,restrictionAsOption,maskComposeOutside]

#print axioms latentWord_section_compose
#print axioms latentWord_independent_expectation
end Green17.TernaryRestrictionPairLaw
