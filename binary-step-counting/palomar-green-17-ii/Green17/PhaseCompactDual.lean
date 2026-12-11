module
public import Green17.PhaseCharacterSeparation
public import Green17.PhaseHaarMoments
public import Green17.PhaseMomentUniqueness
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.MetricSpace.Polish

/-! The exact annihilator as a closed subgroup of a countable torus. -/
public section
open MeasureTheory Set
namespace Green17.PhaseHaar

variable {A : Type*} [AddCommGroup A]

/-- Joint phase states satisfying exact character and resonance relations. -/
@[expose] def phaseDual (R : AddSubgroup A) : AddSubgroup (A → UnitAddCircle) where
  carrier := {p | (∀ a b, p (a+b) = p a + p b) ∧ (∀ r ∈ R, p r = 0)}
  zero_mem' := by simp
  add_mem' := by
    rintro p q ⟨hp,hpR⟩ ⟨hq,hqR⟩
    exact ⟨fun a b => by simp [Pi.add_apply,hp,hq,add_add_add_comm],
      fun r hr => by simp [Pi.add_apply,hpR r hr,hqR r hr]⟩
  neg_mem' := by
    rintro p ⟨hp,hpR⟩
    exact ⟨fun a b => by simp [Pi.neg_apply,hp,add_comm], fun r hr => by simp [Pi.neg_apply,hpR r hr]⟩

theorem phaseDual_isClosed (R : AddSubgroup A) : IsClosed (phaseDual R : Set (A → UnitAddCircle)) := by
  change IsClosed {p : A → UnitAddCircle | (∀ a b, p (a+b) = p a + p b) ∧ (∀ r ∈ R, p r = 0)}
  have h : {p : A → UnitAddCircle | (∀ a b, p (a+b) = p a + p b) ∧ (∀ r ∈ R, p r = 0)} =
      (⋂ a : A, ⋂ b : A, {p | p (a+b) = p a + p b}) ∩
        (⋂ r : R, {p | p r = 0}) := by
    ext p
    simp
  rw [h]
  apply IsClosed.inter
  · exact isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_eq (continuous_apply (a+b)) ((continuous_apply a).add (continuous_apply b))
  · exact isClosed_iInter fun r => isClosed_eq (continuous_apply (r : A)) continuous_const

noncomputable instance phaseDual_compact (R : AddSubgroup A) : CompactSpace (phaseDual R) := by
  let : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  exact isCompact_iff_compactSpace.mp (phaseDual_isClosed R).isCompact

noncomputable instance phaseDual_polish [Countable A] (R : AddSubgroup A) :
    PolishSpace (phaseDual R) := by
  let : PolishSpace UnitAddCircle :=
    (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).isClosedEmbedding.polishSpace
  exact (phaseDual_isClosed R).polishSpace

/-- Evaluation of a compact phase state defines an exact circle character. -/
@[expose] noncomputable def evalPhase (R : AddSubgroup A) (a : A) :
    Multiplicative (phaseDual R) →* Circle where
  toFun p := AddCircle.toCircle (p.toAdd.val a)
  map_one' := AddCircle.toCircle_zero
  map_mul' p q := AddCircle.toCircle_add (p.toAdd.val a) (q.toAdd.val a)

theorem evalPhase_eq_one_iff (R : AddSubgroup A) (a : A) :
    evalPhase R a = 1 ↔ a ∈ R := by
  constructor
  · intro h
    by_contra ha
    obtain ⟨f,hf,hne⟩ := exists_quotient_character_separating R ha
    let p : phaseDual R := ⟨f,⟨f.map_add,hf⟩⟩
    have h0 : AddCircle.toCircle (f a) = 1 :=
      DFunLike.congr_fun h (Multiplicative.ofAdd p)
    apply hne
    exact AddCircle.injective_toCircle one_ne_zero (h0.trans AddCircle.toCircle_zero.symm)
  · intro ha
    apply MonoidHom.ext
    intro p
    change AddCircle.toCircle (p.toAdd.val a) = 1
    have h : p.toAdd.val a = 0 := p.toAdd.property.2 a ha
    simp [h]

theorem continuous_evalPhase (R : AddSubgroup A) (a : A) :
    Continuous (fun p : phaseDual R => AddCircle.toCircle (p.val a)) :=
  AddCircle.continuous_toCircle.comp ((continuous_apply a).comp continuous_subtype_val)

theorem phaseDual_separates (R : AddSubgroup A) :
    ∀ p q : phaseDual R, p ≠ q →
      ∃ a, AddCircle.toCircle (p.val a) ≠ AddCircle.toCircle (q.val a) := by
  intro p q hpq
  by_contra! h
  apply hpq
  exact Subtype.ext (funext fun a => AddCircle.injective_toCircle one_ne_zero (h a))

/-- Pullback is continuous, including when a summation map realizes the common diagonal. -/
@[expose] def pullbackPhase {B : Type*} [AddCommGroup B]
    (R : AddSubgroup A) (S : AddSubgroup B) (f : A →+ B)
    (hf : ∀ r ∈ R, f r ∈ S) : phaseDual S →+ phaseDual R where
  toFun p := ⟨fun a => p.val (f a), ⟨fun a b => by
      change p.val (f (a+b)) = p.val (f a) + p.val (f b)
      rw [map_add,p.property.1],
      fun r hr => p.property.2 _ (hf r hr)⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem continuous_pullbackPhase {B : Type*} [AddCommGroup B]
    (R : AddSubgroup A) (S : AddSubgroup B) (f : A →+ B)
    (hf : ∀ r ∈ R, f r ∈ S) : Continuous (pullbackPhase R S f hf) := by
  apply Continuous.subtype_mk
  change Continuous (fun p : phaseDual S => fun a : A => p.val (f a))
  exact continuous_pi (fun a => (continuous_apply (f a)).comp continuous_subtype_val)

/-- Haar evaluation moments distinguish exact resonances from all other tests. -/
theorem phaseDual_haar_moment (R : AddSubgroup A)
    [MeasurableSpace (phaseDual R)] [BorelSpace (phaseDual R)]
    [MeasurableAdd₂ (phaseDual R)]
    (μ : Measure (phaseDual R)) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    (a : A) :
    (∫ p, (AddCircle.toCircle (p.val a) : ℂ) ∂μ) =
       @ite ℂ (a ∈ R) (Classical.propDecidable _) 1 0 := by
  classical
  by_cases ha : a ∈ R
  · simp only [ite_eq_left ha]
    have he : (fun p : phaseDual R => (AddCircle.toCircle (p.val a) : ℂ)) =
        fun _ => 1 := by funext p; simp [p.property.2 a ha]
    simp [he]
  · simp only [ite_eq_right ha]
    obtain ⟨f,hf,hne⟩ := exists_quotient_character_separating R ha
    let z : phaseDual R := ⟨f,⟨f.map_add,hf⟩⟩
    have hz : (AddCircle.toCircle (z.val a) : ℂ) ≠ 1 := by
      intro hz'
      apply hne
      exact AddCircle.injective_toCircle one_ne_zero
        ((Circle.coe_eq_one.mp hz').trans AddCircle.toCircle_zero.symm)
    let g (p : phaseDual R) : ℂ := AddCircle.toCircle (p.val a)
    change (∫ p, g p ∂μ) = 0
    have hmul : (fun p => g (z+p)) = fun p => g z * g p := by
      funext p
      exact congrArg (fun t : Circle => (t : ℂ)) (AddCircle.toCircle_add (z.val a) (p.val a))
    have hh := MeasureTheory.integral_add_left_eq_self (μ := μ) g z
    rw [hmul,integral_const_mul] at hh
    apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr hz)
    rw [sub_mul,one_mul,hh,sub_self]

theorem phaseDual_measure_ext [Countable A] (R : AddSubgroup A)
    [MeasurableSpace (phaseDual R)] [BorelSpace (phaseDual R)]
    {μ ν : Measure (phaseDual R)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a : A, (∫ p, (AddCircle.toCircle (p.val a) : ℂ) ∂μ) =
      ∫ p, (AddCircle.toCircle (p.val a) : ℂ) ∂ν) : μ = ν := by
  let φ : Multiplicative A →* (phaseDual R → Circle) := {
    toFun := fun a p => AddCircle.toCircle (p.val a.toAdd)
    map_one' := by
      funext p
      exact congrArg _ (p.property.2 0 R.zero_mem) |>.trans AddCircle.toCircle_zero
    map_mul' := by
      intro a b
      funext p
      change AddCircle.toCircle (p.val (a.toAdd+b.toAdd)) = _
      rw [p.property.1, AddCircle.toCircle_add]
      rfl }
  exact measure_ext_of_circle_moments φ (fun a => continuous_evalPhase R a.toAdd)
    (phaseDual_separates R) h

#print axioms phaseDual_haar_moment
#print axioms phaseDual_measure_ext

#print axioms evalPhase_eq_one_iff
#print axioms phaseDual_compact
#print axioms phaseDual_polish
end Green17.PhaseHaar
