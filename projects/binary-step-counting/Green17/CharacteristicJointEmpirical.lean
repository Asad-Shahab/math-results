module
public import Green17.CharacteristicWitnessTables
public import Green17.CharacteristicTripleIdentification

public section
open Filter Set MeasureTheory
open scoped Topology BigOperators
namespace Green17.CharacteristicRefinement
open Green17
open Classical

abbrev EmpiricalTernaryTriple (n : ℕ) := TWord n × TWord n × TWord n

@[expose] noncomputable def empiricalTernaryWeight {n : ℕ} (z : EmpiricalTernaryTriple n) : ℝ :=
  productAtomMass (fun _ => ternaryBaseMass) z.1 z.2.1 z.2.2

theorem empiricalTernaryWeight_nonneg {n : ℕ} (z : EmpiricalTernaryTriple n) :
    0 ≤ empiricalTernaryWeight z := by
  unfold empiricalTernaryWeight productAtomMass
  exact Finset.prod_nonneg fun _ _ => ternaryBaseMass_nonneg _ _ _

theorem empiricalTernaryWeight_total (n : ℕ) :
    ∑ z : EmpiricalTernaryTriple n, empiricalTernaryWeight z = 1 := by
  simp only [Fintype.sum_prod_type, empiricalTernaryWeight]
  simp_rw [ternaryWord_first_marginal]
  exact (ternaryWordMass_mem n).2

@[expose] noncomputable def tripleEmpiricalProbability {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (A : TWord n → Ω) : ProbabilityMeasure (Fin 3 → Ω) :=
  empiricalProbability empiricalTernaryWeight empiricalTernaryWeight_nonneg
    (empiricalTernaryWeight_total n) (fun z => roleWord (A z.1) (A z.2.1) (A z.2.2))

theorem tripleEmpiricalProbability_role {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (A : TWord n → Ω) (j : Fin 3) :
    (tripleEmpiricalProbability A).map (fun z => z j) =
      empiricalProbability (tensorWordMass ternaryNoiseWeight)
        (ternaryWordMass_mem n).1 (ternaryWordMass_mem n).2 A := by
  unfold tripleEmpiricalProbability
  rw [empiricalProbability_map _ _ _ _ _ (measurable_pi_apply j)]
  apply Subtype.ext
  apply Measure.ext
  intro s hs
  let g (z : EmpiricalTernaryTriple n) := roleWord (A z.1) (A z.2.1) (A z.2.2) j
  change (empiricalProbability empiricalTernaryWeight empiricalTernaryWeight_nonneg
    (empiricalTernaryWeight_total n) g : Measure Ω) s =
      (empiricalProbability (tensorWordMass ternaryNoiseWeight)
        (ternaryWordMass_mem n).1 (ternaryWordMass_mem n).2 A : Measure Ω) s
  rw [empiricalProbability_apply _ _ _ _ hs,empiricalProbability_apply _ _ _ _ hs]
  congr 1
  simp only [Fintype.sum_prod_type, empiricalTernaryWeight, Function.comp_apply]
  fin_cases j
  · change (∑ l : TWord n, ∑ x : TWord n, ∑ y : TWord n,
       if A l ∈ s then productAtomMass (fun _ => ternaryBaseMass) l x y else 0) = _
    apply Finset.sum_congr rfl
    intro l _
    by_cases h : A l ∈ s
    · simpa only [h,ite_true] using ternaryWord_first_marginal l
    · simp [h]
  · change (∑ l : TWord n, ∑ x : TWord n, ∑ y : TWord n,
       if A x ∈ s then productAtomMass (fun _ => ternaryBaseMass) l x y else 0) = _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : A x ∈ s
    · simpa only [h,ite_true] using
        (Finset.sum_comm.trans (ternaryWord_middle_marginal x))
    · simp [h]
  · change (∑ l : TWord n, ∑ x : TWord n, ∑ y : TWord n,
       if A y ∈ s then productAtomMass (fun _ => ternaryBaseMass) l x y else 0) = _
    have H (l : TWord n) : (∑ x : TWord n, ∑ y : TWord n,
        if A y ∈ s then productAtomMass (fun _ => ternaryBaseMass) l x y else 0) =
        ∑ y : TWord n, ∑ x : TWord n,
          if A y ∈ s then productAtomMass (fun _ => ternaryBaseMass) l x y else 0 := Finset.sum_comm
    simp_rw [H]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : A y ∈ s
    · simpa only [h,ite_true] using (Finset.sum_comm.trans (ternaryWord_last_marginal y))
    · simp [h]

theorem tripleEmpiricalProbability_cell {n : ℕ} {Ω Y : Type*} [MeasurableSpace Ω]
    (A : TWord n → Ω) (a : Ω → Y) (b : Fin 3 → Y)
    (hb : MeasurableSet {z : Fin 3 → Ω | ∀ j, a (z j) = b j}) :
    (tripleEmpiricalProbability A : Measure (Fin 3 → Ω)).real {z | ∀ j, a (z j) = b j} =
      jointTernaryCells (a ∘ A) b := by
  change ((tripleEmpiricalProbability A : Measure (Fin 3 → Ω)) _).toReal = _
  unfold tripleEmpiricalProbability
  rw [empiricalProbability_toReal _ _ _ _ hb]
  simp only [Fintype.sum_prod_type, empiricalTernaryWeight, jointTernaryCells]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro l _
  have he : (∀ j, a (roleWord (A l) (A x) (A y) j) = b j) ↔
      roleWord ((a ∘ A) l) ((a ∘ A) x) ((a ∘ A) y) = b := by
    rw [funext_iff]
    exact forall_congr' fun j => by fin_cases j <;> rfl
  simp only [mem_ofPred_eq,he]

#print axioms tripleEmpiricalProbability_cell
#print axioms tripleEmpiricalProbability_role
end Green17.CharacteristicRefinement
