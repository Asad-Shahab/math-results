module
public import Green17.CharacteristicTripleTable
public import Mathlib.Tactic.FinCases

/-! Exact finite identification of the ternary characteristic counting table. -/
public section
open scoped BigOperators Topology
namespace Green17.CharacteristicRefinement
open Green17 Filter FiniteFactorEnergy
open Classical

@[expose] def roleWord {Y : Type*} (l x y : Y) : Fin 3 → Y := ![l,x,y]

@[expose] noncomputable def jointTernaryCells {n : ℕ} {Y : Type*}
    (a : TWord n → Y) (b : Fin 3 → Y) : ℝ :=
  ∑ x : TWord n, ∑ y : TWord n, ∑ l : TWord n,
    if roleWord (a l) (a x) (a y) = b then productAtomMass (fun _ => ternaryBaseMass) l x y else 0

theorem jointTernaryCells_nonneg {n : ℕ} {Y : Type*} (a : TWord n → Y) (b : Fin 3 → Y) :
    0 ≤ jointTernaryCells a b :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
    split
    · exact Finset.prod_nonneg fun _ _ => ternaryBaseMass_nonneg _ _ _
    · exact le_rfl

private theorem sum3_rotate {A B C R : Type*} [Fintype A] [Fintype B] [Fintype C]
    [AddCommMonoid R] (F : A → B → C → R) :
    (∑ a, ∑ b, ∑ c, F a b c) = ∑ c, ∑ a, ∑ b, F a b c := by
  calc
    _ = ∑ a, ∑ c, ∑ b, F a b c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem sum4_move_first {A B C D R : Type*} [Fintype A] [Fintype B] [Fintype C]
    [Fintype D] [AddCommMonoid R] (F : A → B → C → D → R) :
    (∑ a, ∑ b, ∑ c, ∑ d, F a b c d) = ∑ b, ∑ c, ∑ d, ∑ a, F a b c d := by
  calc
    _ = ∑ b, ∑ a, ∑ c, ∑ d, F a b c d := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun b _ => (sum3_rotate (fun c d a => F a b c d)).symm

private theorem oneSite_first (a : Fin 3) :
    (∑ x, ∑ y, ternaryBaseMass a x y) = ternaryNoiseWeight a := by
  fin_cases a <;> norm_num [Fin.sum_univ_three,ternaryBaseMass,ternaryAtomSupport,ternaryNoiseWeight]

private theorem oneSite_last (a : Fin 3) :
    (∑ l, ∑ x, ternaryBaseMass l x a) = ternaryNoiseWeight a := by
  fin_cases a <;> norm_num [Fin.sum_univ_three,ternaryBaseMass,ternaryAtomSupport,ternaryNoiseWeight]

theorem ternaryWord_first_marginal {n : ℕ} (l : TWord n) :
    (∑ x : TWord n, ∑ y : TWord n, productAtomMass (fun _ => ternaryBaseMass) l x y) =
      tensorWordMass ternaryNoiseWeight l := by
  unfold productAtomMass tensorWordMass
  rw [sum_two_words_prod (fun i x y => ternaryBaseMass (l i) x y)]
  exact Finset.prod_congr rfl fun i _ => oneSite_first (l i)

theorem ternaryWord_middle_marginal {n : ℕ} (x : TWord n) :
    (∑ y : TWord n, ∑ l : TWord n, productAtomMass (fun _ => ternaryBaseMass) l x y) =
      tensorWordMass ternaryNoiseWeight x := by
  rw [Finset.sum_comm]
  change leftMass (productAtomMass (fun _ => ternaryBaseMass)) x = _
  rw [productAtomMass_left]
  simp only [tensorWordMass,ternaryBaseMass_left_uniform,ternaryNoiseWeight]

theorem ternaryWord_last_marginal {n : ℕ} (y : TWord n) :
    (∑ x : TWord n, ∑ l : TWord n, productAtomMass (fun _ => ternaryBaseMass) l x y) =
      tensorWordMass ternaryNoiseWeight y := by
  rw [Finset.sum_comm]
  unfold productAtomMass tensorWordMass
  rw [sum_two_words_prod (fun i l x => ternaryBaseMass l x (y i))]
  exact Finset.prod_congr rfl fun i _ => oneSite_last (y i)

theorem jointTernaryCells_le_marginal {n : ℕ} {Y : Type*} (a : TWord n → Y) (b : Fin 3 → Y)
    (j : Fin 3) :
    jointTernaryCells a b ≤ cellMass (tensorWordMass ternaryNoiseWeight) a (b j) := by
  let w (l x y : TWord n) := productAtomMass (fun _ => ternaryBaseMass) l x y
  have hle : jointTernaryCells a b ≤ ∑ x, ∑ y, ∑ l,
      if roleWord (a l) (a x) (a y) j = b j then w l x y else 0 := by
    apply Finset.sum_le_sum
    intro x _
    apply Finset.sum_le_sum
    intro y _
    apply Finset.sum_le_sum
    intro l _
    have hw : 0 ≤ w l x y := Finset.prod_nonneg fun _ _ => ternaryBaseMass_nonneg _ _ _
    by_cases h : roleWord (a l) (a x) (a y) = b
    · exact (by simp [h,w])
    · simp only [h,ite_false]
      split <;> simp [hw]
  refine hle.trans_eq ?_
  fin_cases j
  · change (∑ x, ∑ y, ∑ l, if a l = b 0 then w l x y else 0) = _
    rw [sum3_rotate]
    apply Finset.sum_congr rfl
    intro l _
    by_cases h : a l = b 0 <;> simp [h,w,ternaryWord_first_marginal]
  · change (∑ x, ∑ y, ∑ l, if a x = b 1 then w l x y else 0) = _
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : a x = b 1 <;> simp [h,w,ternaryWord_middle_marginal]
  · change (∑ x, ∑ y, ∑ l, if a y = b 2 then w l x y else 0) = _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : a y = b 2 <;> simp [h,w,ternaryWord_last_marginal]

/-- A test constant on cells evaluates against the exact joint three-role table. -/
theorem selfTernaryCorr_cell_table {n : ℕ} {Y : Type*} [Fintype Y]
    (a : TWord n → Y) (m : Y → ℝ) :
    selfTernaryCorr (fun x => (m (a x) : ℂ)) =
      (↑(∑ b : Fin 3 → Y, jointTernaryCells a b * ∏ j : Fin 3, m (b j)) : ℂ) := by
  unfold selfTernaryCorr tensorCorr jointTernaryCells
  push_cast
  simp_rw [Finset.sum_mul]
  conv_rhs => rw [sum4_move_first]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro l _
  symm
  rw [Finset.sum_eq_single (roleWord (a l) (a x) (a y))]
  · simp [roleWord,Fin.prod_univ_three]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem levelApproximation_cell_table {ι : Type} {n : ι → ℕ}
    (mark : ∀ i, TWord (n i) → Bool) (A : CharacteristicLevel n) (i : ι) :
    selfTernaryCorr (levelApproximation mark A i) =
      (↑(∑ b : Fin 3 → A.Cells, jointTernaryCells (A.label i) b *
        ∏ j : Fin 3, cellMoment (tensorWordMass ternaryNoiseWeight)
          (fun x => if mark i x then 1 else 0) (A.label i) (b j) /
          cellMass (tensorWordMass ternaryNoiseWeight) (A.label i) (b j)) : ℂ) :=
  selfTernaryCorr_cell_table (A.label i)
    (cellMean (tensorWordMass ternaryNoiseWeight) (fun x => if mark i x then 1 else 0) (A.label i))

@[expose] noncomputable def indicatorTableCount {ι : Type} {n : ι → ℕ} {l : Filter ι}
    (mark : ∀ i, TWord (n i) → Bool) (A : CharacteristicLevel n)
    (T : TableLimit l (fun i => tensorWordMass (n := n i) ternaryNoiseWeight)
      (fun i x => if mark i x then 1 else 0) A.label) (q : (Fin 3 → A.Cells) → ℝ) : ℂ :=
  (↑(∑ b : Fin 3 → A.Cells, q b * ∏ j : Fin 3, T.moments (b j) / T.masses (b j)) : ℂ)

/-- A stage count is exactly the triple-cell polynomial in its limiting joint
masses and the marked one-role table. No positivity of individual cells is assumed. -/
theorem levelApproximation_tendsto_indicator_table {ι : Type} {n : ι → ℕ}
    {l : Filter ι} [l.NeBot] (mark : ∀ i, TWord (n i) → Bool) (A : CharacteristicLevel n)
    (T : TableLimit l (fun i => tensorWordMass (n := n i) ternaryNoiseWeight)
      (fun i x => if mark i x then 1 else 0) A.label)
    (q : (Fin 3 → A.Cells) → ℝ)
    (hq : ∀ b, Tendsto (fun i => jointTernaryCells (A.label i) b) l (𝓝 (q b))) :
    Tendsto (fun i => selfTernaryCorr (levelApproximation mark A i)) l
      (𝓝 (indicatorTableCount mark A T q)) := by
  let w (i : ι) := tensorWordMass (n := n i) ternaryNoiseWeight
  let f (i : ι) (x : TWord (n i)) : ℝ := if mark i x then 1 else 0
  have hbound (b : Fin 3 → A.Cells) : ∀ᶠ i in l, 0 ≤ jointTernaryCells (A.label i) b ∧
      ∀ j : Fin 3, jointTernaryCells (A.label i) b ≤ cellMass (w i) (A.label i) (b j) ∧
        0 ≤ cellMoment (w i) (f i) (A.label i) (b j) ∧
        cellMoment (w i) (f i) (A.label i) (b j) ≤ cellMass (w i) (A.label i) (b j) := by
    apply Filter.Eventually.of_forall
    intro i
    refine ⟨jointTernaryCells_nonneg _ _,fun j => ⟨jointTernaryCells_le_marginal _ _ _,?_⟩⟩
    exact cellMoment_mem (w i) (f i) _ (ternaryWordMass_mem (n i)).1
      (fun x => by unfold f; split <;> norm_num) (fun x => by unfold f; split <;> norm_num) _
  have H := tendsto_triple_table hq T.mass_tendsto T.moment_tendsto hbound
  exact ((Complex.continuous_ofReal.tendsto _).comp H).congr' (.of_forall fun i =>
    (levelApproximation_cell_table mark A i).symm)

/-- If each finite cascade level has a compatible marked marginal table and
joint triple table, its modeled count converges to the original ultralimit count. -/
theorem characteristicCascade_indicator_table_limit {ι : Type} (U : Ultrafilter ι) (n : ι → ℕ)
    (mark : ∀ i, TWord (n i) → Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
    (base : CharacteristicLevel n) (c : ℂ) (hzero : Tendsto ε atTop (𝓝 0))
    (hc : Tendsto (fun i => selfTernaryCorr (fun x : TWord (n i) =>
      if mark i x then 1 else 0)) (U : Filter ι) (𝓝 c))
    (T : ∀ k, TableLimit (U : Filter ι) (fun i => tensorWordMass (n := n i) ternaryNoiseWeight)
      (fun i x => if mark i x then 1 else 0)
      (characteristicCascade U n mark ε hε base (k+1)).label)
    (q : ∀ k, (Fin 3 → (characteristicCascade U n mark ε hε base (k+1)).Cells) → ℝ)
    (hq : ∀ k b, Tendsto (fun i => jointTernaryCells
      ((characteristicCascade U n mark ε hε base (k+1)).label i) b) (U : Filter ι) (𝓝 (q k b))) :
    Tendsto (fun k => indicatorTableCount mark (characteristicCascade U n mark ε hε base (k+1))
      (T k) (q k)) atTop (𝓝 c) :=
  characteristicCascade_counting_limit U n mark ε hε base c _ hzero hc fun k =>
    levelApproximation_tendsto_indicator_table mark _ (T k) (q k) (hq k)

#print axioms characteristicCascade_indicator_table_limit
#print axioms levelApproximation_cell_table
#print axioms jointTernaryCells_le_marginal
end Green17.CharacteristicRefinement
