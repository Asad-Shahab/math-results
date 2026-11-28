module
public import Green17.CharacteristicTripleIdentification

/-! Canonical ultralimit tables and pushforward coherence of triple-cell laws. -/
public section
open scoped BigOperators Topology
namespace Green17.CharacteristicRefinement
open Green17 Filter FiniteFactorEnergy
open Classical

structure JointTableLimit {ι : Type} {n : ι → ℕ} (U : Ultrafilter ι)
    (A : CharacteristicLevel n) where
  entries : (Fin 3 → A.Cells) → ℝ
  entries_tendsto : ∀ b, Tendsto (fun i => jointTernaryCells (A.label i) b)
    (U : Filter ι) (𝓝 (entries b))

theorem JointTableLimit.nonempty_of_ultrafilter {ι : Type} {n : ι → ℕ} (U : Ultrafilter ι)
    (A : CharacteristicLevel n) : Nonempty (JointTableLimit U A) := by
  have h (b : Fin 3 → A.Cells) (i : ι) :
      jointTernaryCells (A.label i) b ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨jointTernaryCells_nonneg _ _,(jointTernaryCells_le_marginal _ _ 0).trans ?_⟩
    obtain ⟨hw,hw1⟩ := ternaryWordMass_mem (n i)
    rw [← hw1]
    apply Finset.sum_le_sum
    intro x _
    split <;> simp [hw]
  have E (b : Fin 3 → A.Cells) := exists_unit_interval_ultralimit U
    (fun i => jointTernaryCells (A.label i) b) (.of_forall (h b))
  choose q _ hq using E
  exact ⟨⟨q,hq⟩⟩

/-- Joint triple-cell masses commute with every deterministic map of labels. -/
theorem jointTernaryCells_pushforward {n : ℕ} {Y Z : Type*} [Fintype Y]
    (a : TWord n → Y) (π : Y → Z) (c : Fin 3 → Z) :
    jointTernaryCells (fun x => π (a x)) c =
      ∑ b : Fin 3 → Y, if π ∘ b = c then jointTernaryCells a b else 0 := by
  let W (l x y : TWord n) := productAtomMass (fun _ => ternaryBaseMass) l x y
  let B (l x y : TWord n) := roleWord (a l) (a x) (a y)
  have hB (l x y : TWord n) :
      roleWord (π (a l)) (π (a x)) (π (a y)) = π ∘ B l x y := by
    funext j
    fin_cases j <;> rfl
  unfold jointTernaryCells
  simp only [hB]
  have hh (b : Fin 3 → Y) :
      (if π ∘ b = c then
        ∑ x, ∑ y, ∑ l, if B l x y = b then W l x y else 0 else 0) =
      ∑ x, ∑ y, ∑ l, if B l x y = b ∧ π ∘ b = c then W l x y else 0 := by
    by_cases h : π ∘ b = c <;> simp [h]
  change (∑ x, ∑ y, ∑ l, if π ∘ B l x y = c then W l x y else 0) =
    ∑ b, if π ∘ b = c then ∑ x, ∑ y, ∑ l, if B l x y = b then W l x y else 0 else 0
  simp_rw [hh]
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_eq_single (B l x y)]
  · simp
  · intro b _ h
    simp [Ne.symm h]
  · simp

/-- Actual cascade level limits are coherent under their predecessor projection. -/
theorem JointTableLimit.projective {ι : Type} {n : ι → ℕ} {U : Ultrafilter ι}
    (A B : CharacteristicLevel n) (π : B.Cells → A.Cells)
    (hπ : ∀ i x, π (B.label i x) = A.label i x)
    (TA : JointTableLimit U A) (TB : JointTableLimit U B) (c : Fin 3 → A.Cells) :
    TA.entries c = ∑ b : Fin 3 → B.Cells, if π ∘ b = c then TB.entries b else 0 := by
  apply tendsto_nhds_unique (TA.entries_tendsto c)
  have H : Tendsto (fun i => ∑ b : Fin 3 → B.Cells,
      if π ∘ b = c then jointTernaryCells (B.label i) b else 0)
      (U : Filter ι) (𝓝 (∑ b : Fin 3 → B.Cells, if π ∘ b = c then TB.entries b else 0)) := by
    apply tendsto_finsetSum
    intro b _
    by_cases h : π ∘ b = c
    · simpa [h] using TB.entries_tendsto b
    · simp [h]
  refine H.congr' (.of_forall fun i => ?_)
  rw [← jointTernaryCells_pushforward]
  exact congrArg (fun a => jointTernaryCells a c) (funext (hπ i))

/-- The cascade's actual finite marked and joint tables always have ultralimits
along the same original ultrafilter; their table counts converge to the given
original correlation ultralimit. -/
theorem exists_cascade_counting_tables {ι : Type} (U : Ultrafilter ι) (n : ι → ℕ)
    (mark : ∀ i, TWord (n i) → Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
    (base : CharacteristicLevel n) (c : ℂ) (hzero : Tendsto ε atTop (𝓝 0))
    (hc : Tendsto (fun i => selfTernaryCorr (fun x : TWord (n i) =>
      if mark i x then 1 else 0)) (U : Filter ι) (𝓝 c)) :
    let A k := characteristicCascade U n mark ε hε base (k+1)
    ∃ (T : ∀ k, TableLimit (U : Filter ι) (fun i => tensorWordMass (n := n i) ternaryNoiseWeight)
      (fun i x => if mark i x then 1 else 0) (A k).label)
      (Q : ∀ k, JointTableLimit U (A k)),
      Tendsto (fun k => indicatorTableCount mark (A k) (T k) (Q k).entries) atTop (𝓝 c) := by
  let A k := characteristicCascade U n mark ε hε base (k+1)
  let w i := tensorWordMass (n := n i) ternaryNoiseWeight
  let f (i : ι) (x : TWord (n i)) : ℝ := if mark i x then 1 else 0
  let T (k : ℕ) := Classical.choice (TableLimit.nonempty_of_ultrafilter U w f (A k).label
    (fun i => (ternaryWordMass_mem (n i)).1) (fun i => (ternaryWordMass_mem (n i)).2)
    (fun i x => by unfold f; split <;> norm_num) (fun i x => by unfold f; split <;> norm_num))
  let Q (k : ℕ) := Classical.choice (JointTableLimit.nonempty_of_ultrafilter U (A k))
  exact ⟨T,Q,characteristicCascade_indicator_table_limit U n mark ε hε base c hzero hc T
    (fun k => (Q k).entries) (fun k => (Q k).entries_tendsto)⟩

#print axioms exists_cascade_counting_tables
#print axioms JointTableLimit.projective
end Green17.CharacteristicRefinement
