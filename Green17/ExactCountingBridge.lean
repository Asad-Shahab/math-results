module
public import Green17.BadSequence
public import Green17.CharacteristicJointEmpirical
public import Green17.ExactTernarySupportEmpirical

public section
open MeasureTheory Filter Set
open scoped Topology BigOperators ENNReal
namespace Green17
open PhaseHaar CharacteristicRefinement

set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def markF3 {n : ℕ} (A : Finset (F3 n)) (w : TWord n) : Bool := by
  classical
  exact decide (w ∈ A)

theorem markF3_density {n : ℕ} (A : Finset (F3 n)) :
    (∑ x : TWord n, if markF3 A x then tensorWordMass ternaryNoiseWeight x else 0) =
      (A.card : ℝ)/(3 : ℝ)^n := by
  classical
  have hw (x : TWord n) : tensorWordMass ternaryNoiseWeight x = (1/3 : ℝ)^n := by
    simp [tensorWordMass,ternaryNoiseWeight]
  calc
    (∑ x : TWord n, if markF3 A x then tensorWordMass ternaryNoiseWeight x else 0) =
        ∑ x : F3 n, if x ∈ A then (1/3 : ℝ)^n else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : x ∈ A <;> simp only [markF3,decide_eq_true_eq,h,ite_true,ite_false,hw]
    _ = ∑ _x ∈ A, (1/3 : ℝ)^n := by
      rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
    _ = _ := by simp [nsmul_eq_mul,div_pow,div_eq_mul_inv]

theorem selfTernaryCorr_markCells {n : ℕ} (m : TWord n → Bool) :
    selfTernaryCorr (fun x => if m x then 1 else 0) =
      (jointTernaryCells m (fun _ => true) : ℂ) := by
  unfold selfTernaryCorr tensorCorr jointTernaryCells
  simp only [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro l _
  have hf : roleWord (m l) (m x) (m y) = (fun _ => true) ↔ m l = true ∧ m x = true ∧ m y = true := by
    constructor
    · intro h
      exact ⟨congrFun h 0,congrFun h 1,congrFun h 2⟩
    · rintro ⟨hl,hx,hy⟩
      funext j
      fin_cases j <;> assumption
  simp only [hf]
  cases hl : m l <;> cases hx : m x <;> cases hy : m y <;> simp [hf,hl,hx,hy]

@[expose] def supportBinaryWords (n : ℕ) :
    (Fin n → ternaryPhaseSupport) ≃ F3 n × (Fin n → Bool) where
  toFun x := (fun i => (ternaryPhaseSupportEquiv.symm (x i)).1,
    fun i => (ternaryPhaseSupportEquiv.symm (x i)).2)
  invFun x i := ternaryPhaseSupportEquiv (x.1 i,x.2 i)
  left_inv x := by funext i; exact ternaryPhaseSupportEquiv.apply_symm_apply _
  right_inv x := by
    apply Prod.ext <;> funext i
    · exact congrArg Prod.fst (ternaryPhaseSupportEquiv.symm_apply_apply (x.1 i,x.2 i))
    · exact congrArg Prod.snd (ternaryPhaseSupportEquiv.symm_apply_apply (x.1 i,x.2 i))

theorem supportBinaryWords_roles {n : ℕ} (x : Fin n → ternaryPhaseSupport) :
    let p := supportBinaryWords n x
    (fun i => (x i).val 0) = p.1 ∧
    (fun i => (x i).val 1) = p.1 + binaryStep n p.2 ∧
    (fun i => (x i).val 2) = p.1 + 2 • binaryStep n p.2 := by
  let p := supportBinaryWords n x
  have h (i : Fin n) (r : Fin 3) :
      (x i).val r = ternaryRole r (p.1 i,p.2 i) :=
    (congrArg (fun t : ternaryPhaseSupport => t.val r)
      (ternaryPhaseSupportEquiv.apply_symm_apply (x i))).symm
  refine ⟨funext (fun i => ?_),funext (fun i => ?_),funext (fun i => ?_)⟩
  · change (x i).val 0 = p.1 i
    rw [h i 0]
    change ternaryRole 0 (p.1 i,p.2 i) = (p.1 i : Fin 3)
    cases hb : p.2 i
    · change (p.1 i : Fin 3) + 0 = p.1 i
      exact add_zero _
    · change (p.1 i : Fin 3) + 0 = p.1 i
      exact add_zero _
  · rw [h i 1]
    change ternaryRole 1 (p.1 i,p.2 i) = p.1 i + binaryStep n p.2 i
    cases hb : p.2 i <;> simp [ternaryRole,binaryStep,hb]
  · rw [h i 2]
    change ternaryRole 2 (p.1 i,p.2 i) = p.1 i + 2 • binaryStep n p.2 i
    cases hb : p.2 i <;> simp [ternaryRole,binaryStep,hb,two_nsmul] <;> rfl

theorem supportBinaryWords_mark_iff {n : ℕ} (A : Finset (F3 n))
    (x : Fin n → ternaryPhaseSupport) :
    (∀ a : Fin 3, markF3 A (fun i => (x i).val (progressionCountingRole a)) = true) ↔
      let p := supportBinaryWords n x
      p.1 ∈ A ∧ p.1 + binaryStep n p.2 ∈ A ∧ p.1 + 2 • binaryStep n p.2 ∈ A := by
  let p := supportBinaryWords n x
  have e : (∀ a : Fin 3, markF3 A (fun i => (x i).val (progressionCountingRole a)) = true) ↔
      ∀ a : Fin 3, markF3 A (fun i => (x i).val a) = true := by
    constructor
    · intro h j
      simpa only [Equiv.apply_symm_apply] using h (progressionCountingRole.symm j)
    · intro h j
      exact h _
  rw [e]
  rcases supportBinaryWords_roles x with ⟨h0,h1,h2⟩
  have L (w : F3 n) : markF3 A w = true ↔ w ∈ A := by simp [markF3]
  constructor
  · intro h
    exact ⟨(L _).mp ((congrArg (markF3 A) h0) ▸ h 0),
      (L _).mp ((congrArg (markF3 A) h1) ▸ h 1),
      (L _).mp ((congrArg (markF3 A) h2) ▸ h 2)⟩
  · rintro ⟨ha,hb,hc⟩ j
    fin_cases j
    · exact (congrArg (markF3 A) h0).trans ((L _).mpr ha)
    · exact (congrArg (markF3 A) h1).trans ((L _).mpr hb)
    · exact (congrArg (markF3 A) h2).trans ((L _).mpr hc)

set_option maxHeartbeats 600000 in
theorem selfTernaryCorr_markF3 {n : ℕ} (A : Finset (F3 n)) :
    selfTernaryCorr (fun x => if markF3 A x then 1 else 0) =
      Complex.ofReal ((numRestrictedAPsWithDiagonal A : ℝ)/(6 : ℝ)^n) := by
  classical
  rw [selfTernaryCorr_markCells]
  refine congrArg Complex.ofReal ?_
  let m := markF3 A
  let B : Set (Fin 3 → Bool) := {z | ∀ j, z j = true}
  have hB : MeasurableSet B := by
    rw [show B = ⋂ j : Fin 3, (fun z : Fin 3 → Bool => z j) ⁻¹' {true} from Set.ofPred_forall _]
    exact MeasurableSet.iInter fun j => measurable_pi_apply j (measurableSet_singleton _)
  have hMass : (tripleEmpiricalProbability m : Measure (Fin 3 → Bool)).real B =
      jointTernaryCells m (fun _ => true) := tripleEmpiricalProbability_cell m id (fun _ => true) hB
  change (jointTernaryCells m (fun _ => true) : ℝ) = _
  rw [← hMass,← ternarySupportWords_push_counting n m]
  rw [← finiteWordEmpirical_apply_eq_measure_map,Measure.real,empiricalProbability_toReal _ _ _ _ hB]
  let p (a : F3 n × (Fin n → Bool)) : Prop :=
    a.1 ∈ A ∧ a.1 + binaryStep n a.2 ∈ A ∧ a.1 + 2 • binaryStep n a.2 ∈ A
  have hW (x : Fin n → ternaryPhaseSupport) :
      coordinateProductWeight (fun (_ : Fin n) t =>
        (ternaryPhaseProbability : Measure ternaryPhaseSupport).real {t}) x = (1/6 : ℝ)^n := by
    unfold coordinateProductWeight
    simp_rw [ternaryPhaseProbability_atom]
    simp
  have hs (x : Fin n → ternaryPhaseSupport) :
      (fun a => m (fun i => (x i).val (progressionCountingRole a))) ∈ B ↔ p (supportBinaryWords n x) :=
    supportBinaryWords_mark_iff A x
  simp only [hW,hs]
  rw [show (∑ x : Fin n → ternaryPhaseSupport, if p (supportBinaryWords n x) then (1/6 : ℝ)^n else 0) =
    ∑ a : F3 n × (Fin n → Bool), if p a then (1/6 : ℝ)^n else 0 from
      Fintype.sum_equiv (supportBinaryWords n) _ _ (fun _ => rfl)]
  rw [numRestrictedAPsWithDiagonal_eq_card_binary, Nat.card_eq_fintype_card]
  change (∑ a, if p a then (1/6 : ℝ)^n else 0) = (Fintype.card {a // p a} : ℝ)/(6 : ℝ)^n
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Fintype.card_subtype]
  simp only [div_eq_mul_inv,one_mul,inv_pow]

#print axioms selfTernaryCorr_markF3
end Green17
