module
public import Green17.CharacteristicLimitIteration

/-! Bounded characteristic iteration on one ultrafilter, with actual atom-free grids. -/
public section
open scoped BigOperators Topology
namespace Green17.CharacteristicRefinement
open Green17 Filter FiniteFactorEnergy CharacteristicQuantization MeasureTheory
open Classical

/-- A finite runtime-sized family of witness sequences. Each adjoined witness
has its own cutoff and offsets, fixed across the original ultrafilter. -/
inductive LimitCharacteristicPartitionOver {ι : Type} (U : Ultrafilter ι) (n : ι → ℕ)
    (Y : Type) (D : ℕ) (q : ℝ) : ℕ → Type
  | start : LimitCharacteristicPartitionOver U n Y D q 0
  | extend {r : ℕ} (old : LimitCharacteristicPartitionOver U n Y D q r)
      (P : ∀ i, UnitPhaseWord (Fin (n i)) (Fin 3))
      (L : ∀ i, TWord (n i) → ℂ) (M o₁ o₂ : ℝ)
      (bounds : ∀ᶠ i in (U : Filter ι), (∀ j, (P i).val j 0 = 1) ∧
        (∀ k, D < ternaryWordDegree k → complexTernaryCoeff (L i) k = 0) ∧
        CharacteristicQuantization.energy (tensorWordMass ternaryNoiseWeight)
          (fun x => L i x * wordProductTest (P i).val x) ≤ 1)
      (grid : WitnessGridLimit (l := (U : Filter ι))
        (fun i => tensorWordMass (n := n i) ternaryNoiseWeight)
        (fun i => (ternaryWordMass_mem (n i)).1) (fun i => (ternaryWordMass_mem (n i)).2)
        (fun i x => L i x * wordProductTest (P i).val x) M o₁ o₂ q) :
      LimitCharacteristicPartitionOver U n Y D q (r+1)

@[expose] noncomputable def LimitCharacteristicPartitionOver.Label {ι : Type} {U : Ultrafilter ι}
    {n : ι → ℕ} {Y : Type} {D r : ℕ} {q : ℝ} (A : LimitCharacteristicPartitionOver U n Y D q r) : Type :=
  match A with
  | .start => Y
  | .extend old _ _ M o₁ o₂ _ _ => old.Label × Option ↥(shiftedBins M o₁ o₂ q)

noncomputable instance LimitCharacteristicPartitionOver.labelFintype {ι : Type} {U : Ultrafilter ι}
    {n : ι → ℕ} {Y : Type} {D r : ℕ} {q : ℝ} [Fintype Y] (A : LimitCharacteristicPartitionOver U n Y D q r) :
    Fintype A.Label := by
  induction A with
  | start => exact inferInstanceAs (Fintype Y)
  | extend old P L M o₁ o₂ h hgrid ih =>
    exact @instFintypeProd _ _ ih (inferInstanceAs (Fintype (Option ↥(shiftedBins M o₁ o₂ q))))

@[expose] noncomputable def LimitCharacteristicPartitionOver.label {ι : Type} {U : Ultrafilter ι}
    {n : ι → ℕ} {Y : Type} {D r : ℕ} {q : ℝ} (A : LimitCharacteristicPartitionOver U n Y D q r) (hq : 0 < q)
    (base : ∀ i, TWord (n i) → Y) (i : ι) (x : TWord (n i)) : A.Label :=
  match A with
  | .start => base i x
  | .extend old P L M o₁ o₂ _ _ =>
    (old.label hq base i x,shiftedFiniteLabel M o₁ o₂ q hq (L i x * wordProductTest (P i).val x))

@[expose] noncomputable def LimitCharacteristicPartitionOver.forget {ι : Type} {U : Ultrafilter ι}
    {n : ι → ℕ} {Y : Type} {D r : ℕ} {q : ℝ} (A : LimitCharacteristicPartitionOver U n Y D q r) :
    A.Label → Y :=
  match A with
  | .start => id
  | .extend old _ _ _ _ _ _ _ => fun y => old.forget y.1

theorem LimitCharacteristicPartitionOver.forget_label {ι : Type} {U : Ultrafilter ι}
    {n : ι → ℕ} {Y : Type} {D r : ℕ} {q : ℝ} (A : LimitCharacteristicPartitionOver U n Y D q r)
    (hq : 0 < q) (base : ∀ i, TWord (n i) → Y) (i : ι) (x : TWord (n i)) :
    A.forget (A.label hq base i x) = base i x := by
  induction A with
  | start => rfl
  | extend _ _ _ _ _ _ _ _ ih => exact ih

/-- Expose the countable collection of phase families by finite stage offsets. -/
@[expose] noncomputable def LimitCharacteristicPartitionOver.phases
    {ι : Type} {U : Ultrafilter ι} {n : ι → ℕ} {Y : Type} {D r : ℕ} {q : ℝ}
    (A : LimitCharacteristicPartitionOver U n Y D q r) :
    Fin r → (∀ i, UnitPhaseWord (Fin (n i)) (Fin 3)) :=
  match A with
  | .start => Fin.elim0
  | .extend old P _ _ _ _ _ _ => Fin.snoc old.phases P

/-- On one original ultrafilter, finitely many atom-free witness grids make
the indicator residual characteristic at any supplied tolerance. -/
theorem exists_limit_characteristic_partition_over (ε : ℝ) (hε : 0 < ε) :
    ∃ (N D : ℕ) (δ : ℝ) (hδ : 0 < δ), δ ≤ 1 ∧
      ∀ {ι Y : Type} [Fintype Y] (U : Ultrafilter ι) (n : ι → ℕ)
        (mark : ∀ i, TWord (n i) → Bool) (base : ∀ i, TWord (n i) → Y),
      ∃ (r : ℕ) (_ : r ≤ N) (A : LimitCharacteristicPartitionOver U n Y D (δ/8) r),
        ∀ᶠ i in (U : Filter ι), ∀ g h : TWord (n i) → ℂ,
          (∀ x, ‖g x‖ ≤ 1) → (∀ x, ‖h x‖ ≤ 1) →
          ‖tensorCorr ternaryBaseMass g
            (residual (tensorWordMass ternaryNoiseWeight) (fun x => if mark i x then 1 else 0)
              (A.label (by positivity) base i)) h‖ < ε := by
  obtain ⟨D,δ,hδ,hδ1,inverse⟩ := exists_eventual_ternary_characteristic_witness ε hε
  let c := δ^2/16
  have hc : 0 < c := by positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (1/c)
  have hN' : 1 < (N : ℝ)*c := (div_lt_iff₀ hc).mp hN
  refine ⟨N,D,δ,hδ,hδ1,?_⟩
  intro ι Y inst U n mark base
  have hq : 0 < δ/8 := by positivity
  let w (i : ι) := tensorWordMass (n := n i) ternaryNoiseWeight
  let f (i : ι) (x : TWord (n i)) : ℝ := if mark i x then 1 else 0
  have hw (i : ι) := (ternaryWordMass_mem (n i)).1
  have hw1 (i : ι) := (ternaryWordMass_mem (n i)).2
  have hf0 (i : ι) (x : TWord (n i)) : 0 ≤ f i x := by unfold f; split <;> norm_num
  have hf1 (i : ι) (x : TWord (n i)) : f i x ≤ 1 := by unfold f; split <;> norm_num
  let S (r : ℕ) := LimitCharacteristicPartitionOver U n Y D (δ/8) r
  let T (r : ℕ) (A : S r) : TableLimit (U : Filter ι) w f (A.label hq base) :=
    Classical.choice (TableLimit.nonempty_of_ultrafilter U w f _ hw hw1 hf0 hf1)
  let E (r : ℕ) (A : S r) := (T r A).energy
  let Good (r : ℕ) (A : S r) :=
    ∀ᶠ i in (U : Filter ι), ∀ g h : TWord (n i) → ℂ,
      (∀ x, ‖g x‖ ≤ 1) → (∀ x, ‖h x‖ ≤ 1) →
      ‖tensorCorr ternaryBaseMass g (residual (w i) (f i) (A.label hq base i)) h‖ < ε
  have next (r : ℕ) (A : S r) (hbad : ¬Good r A) :
      ∃ B : S (r+1), E r A+c ≤ E (r+1) B := by
    have hbad' : ∀ᶠ i in (U : Filter ι), ∃ g h : TWord (n i) → ℂ,
        (∀ x, ‖g x‖ ≤ 1) ∧ (∀ x, ‖h x‖ ≤ 1) ∧
        ε ≤ ‖tensorCorr ternaryBaseMass g (residual (w i) (f i) (A.label hq base i)) h‖ := by
      have H := Ultrafilter.eventually_not.mpr hbad
      filter_upwards [H] with i hi
      push Not at hi
      obtain ⟨g,h,hg,hh,hh'⟩ := hi
      exact ⟨g,h,hg,hh,hh'⟩
    obtain ⟨P,L,hPL⟩ := inverse n f (A.label hq base) hf0 hf1 hbad'
    let V (i : ι) (x : TWord (n i)) := L i x * wordProductTest (P i).val x
    let Z := A.Label
    let : TopologicalSpace Z := ⊥
    have : DiscreteTopology Z := ⟨rfl⟩
    let : MeasurableSpace Z := borel Z
    have : BorelSpace Z := ⟨rfl⟩
    have hevPow := hPL.mono (fun _ h => h.2.2.1)
    obtain ⟨μ,hμ⟩ := exists_eventual_marked_witness_law U w hw hw1 (A.label hq base) mark V hevPow
    have hMs : 4/δ < 8/δ := div_lt_div_of_pos_right (by norm_num) hδ
    obtain ⟨M,hM,o₁,_,o₂,_,certificate,⟨old⟩,⟨new⟩⟩ :=
      exists_compatible_shifted_tables w hw hw1 (A.label hq base) mark V μ hμ (4/δ) (8/δ) (δ/8) hMs hq
    let B : S (r+1) := .extend A P L M o₁ o₂ (hPL.mono (fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩)) certificate
    refine ⟨B,?_⟩
    have hG := old.shifted_gain hw hw1 hf0 hf1 V δ M o₁ o₂ hδ hδ1 hM.1.le
      (hPL.mono (fun _ h => h.2.2)) new
    have hO : E r A = old.energy := TableLimit.energy_unique (T r A) old hw hf0 hf1
    have hB : E (r+1) B = new.energy := TableLimit.energy_unique (T (r+1) B) new hw hf0 hf1
    rw [hO,hB]
    exact hG
  exact bounded_energy_induction S E Good .start c
    ((T 0 .start).energy_mem hw hw1 hf0 hf1).1
    (fun r A => ((T r A).energy_mem hw hw1 hf0 hf1).2) next N hN'

#print axioms exists_limit_characteristic_partition_over
end Green17.CharacteristicRefinement
