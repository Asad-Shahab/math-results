module
public import Green17.PhaseWitnessMass
public import Green17.PaddedShortlist

/-! Shortlists of actual unit phase products on every frozen section,
represented by global arrays padded by the trivial phase outside the mask. -/
public section
open scoped BigOperators
namespace Green17
open Classical
variable {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]

omit [Fintype I] [Fintype S] in
@[expose] def unitPhaseRestrict (m : Finset I) (P : UnitPhaseWord I S) : UnitPhaseWord ↥m S :=
  ⟨fun i => P.val i.val,fun i a => P.property i.val a⟩

omit [Fintype I] [Fintype S] in
@[expose] def unitPhaseExtend (m : Finset I) (P : UnitPhaseWord ↥m S) : UnitPhaseWord I S :=
  ⟨fun i a => if hi : i ∈ m then P.val ⟨i,hi⟩ a else 1, fun i a => by
    dsimp only
    split
    · exact P.property _ _
    · exact norm_one⟩

omit [Fintype I] [Fintype S] in
@[simp] theorem unitPhaseRestrict_extend (m : Finset I) (P : UnitPhaseWord ↥m S) :
    unitPhaseRestrict m (unitPhaseExtend m P) = P := by
  apply Subtype.ext
  funext i a
  simp [unitPhaseRestrict,unitPhaseExtend]

omit [Fintype I] [Fintype S] in
theorem unitPhaseExtend_injective (m : Finset I) :
    Function.Injective (unitPhaseExtend (S := S) m) := by
  intro P Q h
  simpa using congrArg (unitPhaseRestrict m) h

omit [Fintype I] [DecidableEq I] in
theorem maskDistance_eq_restrict (m : Finset I) (σ : S) (P Q : UnitPhaseWord I S) :
    maskedPhaseDistance m σ P.val Q.val =
      canonicalPhaseDistanceSq σ (unitPhaseRestrict m P).val (unitPhaseRestrict m Q).val := by
  unfold maskedPhaseDistance canonicalPhaseDistanceSq unitPhaseRestrict
  exact (Finset.sum_coe_sort m (fun i => ∑ x : S,
    ‖canonicalPhase σ (P.val i) x-canonicalPhase σ (Q.val i) x‖^2)).symm

/-- Build all local witness shortlists with constants independent of the mask
and the frozen exterior assignment. -/
theorem exists_section_phase_lists
    (η ε δ : ℝ) (σ : S) (w : I → S → ℝ) (f : (I → S) → ℂ)
    (hη : 0 < η) (hε : 0 < ε) (hδ : 0 < δ) (hgap : δ < ε^2)
    (hw : ∀ i x, η ≤ w i x) (hw1 : ∀ i, ∑ x, w i x = 1) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∃ L : (m : Finset I) → ({i : I // i ∉ m} → S) → Finset (UnitPhaseWord I S),
      ∀ m a, ((L m a).card : ℝ) ≤ 1/(ε^2-δ) ∧
        (∀ Q ∈ L m a, ε ≤ phaseSliceScore (fun i => i ∈ m) w f Q.val a) ∧
        (∀ P : UnitPhaseWord I S, ε ≤ phaseSliceScore (fun i => i ∈ m) w f P.val a →
          ∃ Q ∈ L m a, maskedPhaseDistance m σ P.val Q.val ≤ -Real.log δ/(η^2/4)) := by
  have H (m : Finset I) (a : {i : I // i ∉ m} → S) := exists_local_phase_shortlist
    η ε δ σ (fun i : ↥m => w i.val) (freezeOutside m f a)
    hη hε hδ hgap (fun i => hw i.val) (fun i => hw1 i.val) (fun x => hf _)
  choose L hL using H
  let emb (m : Finset I) : UnitPhaseWord ↥m S ↪ UnitPhaseWord I S :=
    ⟨unitPhaseExtend m,unitPhaseExtend_injective m⟩
  refine ⟨fun m a => (L m a).map (emb m),?_⟩
  intro m a
  obtain ⟨hcard,hcor,hcover⟩ := hL m a
  have hscore (P : UnitPhaseWord I S) :
      phaseSliceScore (fun i => i ∈ m) w f P.val a =
      ‖finiteWeightedInner (fun x : ↥m → S => ∏ i, w i.val (x i))
        (freezeOutside m f a) (wordProductTest (unitPhaseRestrict m P).val)‖ := by
    rw [phaseSliceScore_finite_eq]
    unfold phaseFreezeScore maskWeight unitPhaseRestrict
    rfl
  refine ⟨by simpa using hcard,?_ ,?_⟩
  · intro P hP
    obtain ⟨Q,hQ,rfl⟩ := Finset.mem_map.mp hP
    change ε ≤ phaseSliceScore (fun i => i ∈ m) w f (unitPhaseExtend m Q).val a
    rw [hscore,unitPhaseRestrict_extend]
    exact hcor Q hQ
  · intro P hp
    rw [hscore] at hp
    obtain ⟨Q,hQ,hd⟩ := hcover (unitPhaseRestrict m P) hp
    refine ⟨unitPhaseExtend m Q,Finset.mem_map.mpr ⟨Q,hQ,rfl⟩,?_⟩
    rwa [maskDistance_eq_restrict,unitPhaseRestrict_extend]

#print axioms exists_section_phase_lists
end Green17
