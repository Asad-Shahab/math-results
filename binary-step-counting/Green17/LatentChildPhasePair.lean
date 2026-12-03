module
public import Green17.ChildPhasePair
public import Green17.TernaryLatentEvent
public import Green17.GlobalPhaseChoice

/-! Transfer the child phase-pair lower bound into the stationary ternary source law. -/
public section
open scoped BigOperators
namespace Green17.TernaryRestrictionPairLaw
open Classical
variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem mem_maskFinset_iff (p : I → Bool) (i : I) :
    i ∈ maskFinset p ↔ p i = true := by simp [maskFinset]

omit [DecidableEq I] in
theorem childMask_subset (p c : I → Bool) : maskFinset (childMask p c) ⊆ maskFinset p := by
  intro i h
  simp [mem_maskFinset_iff, childMask] at h ⊢
  exact h.1

omit [DecidableEq I] in
@[expose] noncomputable def oldExteriorFinset (p : I → Bool) (z : OldExterior p) :
    {i : I // i ∉ maskFinset p} → Letter :=
  fun i => z ⟨i.val, fun h => i.property ((mem_maskFinset_iff _ _).mpr h)⟩

omit [DecidableEq I] in
@[expose] noncomputable def childFillFinset (p c : I → Bool) :
    ChildFill p c ≃ ({i : ↥(maskFinset p) // i.val ∉ maskFinset (childMask p c)} → Letter) where
  toFun x i := x ⟨⟨i.val.val,(mem_maskFinset_iff _ _).mp i.val.property⟩,
    fun h => i.property ((mem_maskFinset_iff _ _).mpr h)⟩
  invFun x i := x ⟨⟨i.val.val,(mem_maskFinset_iff _ _).mpr i.val.property⟩,
    fun h => i.property ((mem_maskFinset_iff _ _).mp h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem childPair_finset_compose (p c : I → Bool) (z : OldExterior p) (x y : ChildFill p c) :
    oldExteriorFinset (childMask p c) (fun i => ((childPair p c z x y).2 i).1) =
      maskComposeOutside (fun i => i ∈ maskFinset p) (fun i => i ∈ maskFinset (childMask p c))
        (oldExteriorFinset p z) (childFillFinset p c x) ∧
    oldExteriorFinset (childMask p c) (fun i => ((childPair p c z x y).2 i).2) =
      maskComposeOutside (fun i => i ∈ maskFinset p) (fun i => i ∈ maskFinset (childMask p c))
        (oldExteriorFinset p z) (childFillFinset p c y) := by
  constructor <;> funext i <;>
    by_cases h : p i.val = true <;>
      simp [oldExteriorFinset,childPair,maskComposeOutside,childFillFinset,h,mem_maskFinset_iff]

omit [DecidableEq I] in
@[expose] noncomputable def latentPhasePairEvent
    (σ : Letter) (T : ℝ)
    (L : (m : Finset I) → ({i : I // i ∉ m} → Letter) → Finset (UnitPhaseWord I Letter))
    (b : BernoulliRestriction I (Letter × Letter)) : Prop :=
  ∃ Q ∈ L (maskFinset b.1) (oldExteriorFinset b.1 (fun i => (b.2 i).1)),
    ∃ R ∈ L (maskFinset b.1) (oldExteriorFinset b.1 (fun i => (b.2 i).2)),
      maskedPhaseDistance (maskFinset b.1) σ Q.val R.val ≤ 4*T


set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- The full event bound, in exactly the latent source probability space. -/
theorem latent_phase_pair_mass
    (ρ ε T : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hε : 0 ≤ ε) (σ : Letter)
    (f : (I → Letter) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (G : ∀ p : I → Bool, OldExterior p → Prop)
    (L : (m : Finset I) → ({i : I // i ∉ m} → Letter) → Finset (UnitPhaseWord I Letter))
    (hG : ∀ p z, G p z → ∃ P : UnitPhaseWord I Letter,
      ε ≤ phaseSliceScore (fun i => i ∈ maskFinset p) (fun _ => ternaryNoiseWeight) f
        P.val (oldExteriorFinset p z))
    (hL : ∀ (m : Finset I) (z : {i : I // i ∉ m} → Letter) (P : UnitPhaseWord I Letter),
      ε/2 ≤ phaseSliceScore (fun i => i ∈ m) (fun _ => ternaryNoiseWeight) f P.val z →
        ∃ Q ∈ L m z, maskedPhaseDistance m σ P.val Q.val ≤ T) :
    (ε/2)^2 * (∑ p : I → Bool, bernoulliWordMass ρ p *
      ∑ z : OldExterior p, uniformWord z * (if G p z then 1 else 0)) ≤
      ∑ a : I → Source, (∏ i, sourceMass ρ (a i)) *
        (if latentPhasePairEvent σ T L (optionAsRestriction (fun i => outcome (a i))) then 1 else 0) := by
  apply latentWord_event_lower ρ _ hρ hρ1 G (latentPhasePairEvent σ T L)
  intro p c z hgood
  obtain ⟨P,hP⟩ := hG p z hgood
  have h := child_phase_pair_mass (maskFinset p) (maskFinset (childMask p c))
    (childMask_subset p c) σ (fun _ => ternaryNoiseWeight) f P (oldExteriorFinset p z)
      ε T (L (maskFinset (childMask p c))) hε
      (fun _ _ => by norm_num [ternaryNoiseWeight])
      (fun _ => by simp [ternaryNoiseWeight]) hf hP (fun z => hL _ z P)
  refine h.trans_eq ?_
  symm
  let : Fintype ↥(maskFinset p) := Subtype.fintype (fun i : I => i ∈ maskFinset p)
  let e := childFillFinset p c
  apply Fintype.sum_equiv e
  intro x
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv e
  intro y
  have hcomp := childPair_finset_compose p c z x y
  change uniformWord x * (uniformWord y *
      (if latentPhasePairEvent σ T L (childPair p c z x y) then 1 else 0)) = _
  have hEvent :
      latentPhasePairEvent σ T L (childPair p c z x y) ↔
        ∃ Q ∈ L (maskFinset (childMask p c))
          (maskComposeOutside (fun i => i ∈ maskFinset p) (fun i => i ∈ maskFinset (childMask p c))
            (oldExteriorFinset p z) (e x)),
        ∃ R ∈ L (maskFinset (childMask p c))
          (maskComposeOutside (fun i => i ∈ maskFinset p) (fun i => i ∈ maskFinset (childMask p c))
            (oldExteriorFinset p z) (e y)),
        maskedPhaseDistance (maskFinset (childMask p c)) σ Q.val R.val ≤ 4*T := by
    unfold latentPhasePairEvent
    change (∃ Q ∈ L (maskFinset (childMask p c))
        (oldExteriorFinset (childMask p c) (fun i => ((childPair p c z x y).2 i).1)),
      ∃ R ∈ L (maskFinset (childMask p c))
        (oldExteriorFinset (childMask p c) (fun i => ((childPair p c z x y).2 i).2)),
        maskedPhaseDistance (maskFinset (childMask p c)) σ Q.val R.val ≤ 4*T) ↔ _
    rw [hcomp.1,hcomp.2]
  have hweight (w : ChildFill p c) : uniformWord w =
      ∏ i : {i : ↥(maskFinset p) // i.val ∉ maskFinset (childMask p c)}, ternaryNoiseWeight (e w i) := by
    unfold uniformWord
    refine Fintype.prod_equiv ?_ _ _ ?_
    · exact {
        toFun := fun i => ⟨⟨i.val.val,(mem_maskFinset_iff _ _).mpr i.val.property⟩,
          fun h => i.property ((mem_maskFinset_iff _ _).mp h)⟩
        invFun := fun i => ⟨⟨i.val.val,(mem_maskFinset_iff _ _).mp i.val.property⟩,
          fun h => i.property ((mem_maskFinset_iff _ _).mpr h)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    · intro i
      rfl
  rw [hweight x,hweight y]
  by_cases he : latentPhasePairEvent σ T L (childPair p c z x y)
  · simp only [he, hEvent.mp he, ite_true, mul_one]
  · rw [ite_eq_right (mt hEvent.mpr he)]
    simp only [he,ite_false,mul_zero]

#print axioms latent_phase_pair_mass
end Green17.TernaryRestrictionPairLaw
