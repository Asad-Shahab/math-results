module
public import Green17.PhysicalSelectiveTests

public section
open Filter MeasureTheory
open scoped BigOperators Topology
namespace Green17.PhaseHaar

variable (N : ℕ → ℕ) (c : ℕ → ∀ i, (Fin (N i) → Fin 3) → ℝ)
variable (d : ℕ → ℕ) (R W : ℕ → ℝ)

@[expose] noncomputable def prefixTestTailDelta
    (s : Finset (ℕ × Fin 3)) (β : s → ℝ) (t : ℝ) (m : ℕ) : ℝ :=
  ((∑ j : s, (t * β j)^2) * ∑ j : s, W j.val.1)/(m+1 : ℝ)

/-- For each finite test the selective replacement error vanishes as the
retained prefix grows, even though the original experiments vary in dimension. -/
theorem physicalPrefix_error
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (hd : ∀ r i w, d r < siteModeDegree w → c r i w = 0)
    (hR : ∀ r i, (∑ w, (c r i w)^2) ≤ (R r)^2)
    (hW : ∀ r, 0 ≤ W r)
    (hTail : ∀ r i m (a : Fin (N i)), r < i → m ≤ a.val →
      modeInfluence (c r i) a ≤ W r/(m+1 : ℝ))
    (s : Finset (ℕ × Fin 3)) (β : s → ℝ) (t : ℝ) :
    ∃ (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧ ∀ m, ∀ᶠ i in (U : Filter ℕ),
       dist (hybridCharacteristic (fun _ : Fin (N i) => false)
              (fun j : s => c j.val.1 i) (fun j => j.val.2) β t)
            (hybridCharacteristic (physicalPrefixMask N m)
              (fun j : s => c j.val.1 i) (fun j => j.val.2) β t) ≤ ε m := by
  let D := s.sup Prod.fst
  let D' := s.sup (fun j => d j.1)
  let A : ℝ := ∑ j : s, (t * β j)^2
  let B : ℝ := ∑ j : s, W j.val.1
  let E : ℝ := ∑ j : s, (R j.val.1)^2
  let C : ℝ := 216*36^(2*D')
  let δ (m : ℕ) := prefixTestTailDelta W s β t m
  let ε (m : ℕ) := C * Real.sqrt (δ m) * (D' : ℝ) * (3*A*E)
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB : 0 ≤ B := Finset.sum_nonneg fun j _ => hW j.val.1
  have hDzero : Tendsto δ atTop (𝓝 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (A*B)
    simpa only [δ,prefixTestTailDelta,A,B,mul_zero,mul_one_div] using h
  have hz : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun m => Real.sqrt (δ m)) atTop (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hDzero
    have h2 := Tendsto.const_mul C h1
    have h3 := Tendsto.mul_const (D' : ℝ) h2
    have h4 := Tendsto.mul_const (3*A*E) h3
    simpa only [Real.sqrt_zero,mul_zero,zero_mul] using h4
  refine ⟨ε,hz,fun m => ?_⟩
  have hi : ∀ᶠ i in (U : Filter ℕ), D+1 ≤ i :=
    hU (eventually_ge_atTop (D+1))
  filter_upwards [hi] with i hi
  let f (j : s) := c j.val.1 i
  let role (j : s) := j.val.2
  let k := hybridTestRoleCoefficients f role β t
  have hk (j : s) : j.val.1 < i :=
    (Finset.le_sup (f := Prod.fst) j.property).trans_lt (Nat.lt_of_succ_le hi)
  have hd' (j : s) w (hw : D' < siteModeDegree w) : f j w = 0 :=
    hd _ _ _ ((Finset.le_sup (f := fun z => d z.1) j.property).trans_lt hw)
  have hInf (a : Fin (N i)) (ha : (fun _ : Fin (N i) => false) a ≠ physicalPrefixMask N m a)
      (r : Fin 3) : modeInfluence (k r) a ≤ δ m := by
    have hm : m ≤ a.val := by
      by_contra h
      exact ha (by simp [physicalPrefixMask,Nat.lt_of_not_ge h])
    refine (hybridTestRoleCoefficients_influence f role β t r a).trans ?_
    change A * (∑ j : s, modeInfluence (f j) a) ≤ _
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset s)) (fun j _ => hTail j.val.1 i m a (hk j) hm)
    apply (mul_le_mul_of_nonneg_left h hA).trans
    have hS : (∑ j : s, W j.val.1/(m+1 : ℝ)) = B/(m+1 : ℝ) := (Finset.sum_div _ _ _).symm
    rw [hS,← mul_div_assoc]
    rfl
  have hE : (∑ r, ∑ w, (k r w)^2) ≤ 3*A*E := by
    have he (r : Fin 3) : (∑ w, (k r w)^2) ≤ A*E := by
      apply (hybridTestRoleCoefficients_energy f role β t r).trans
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => hR j.val.1 i)) hA
    calc
      _ ≤ ∑ _r : Fin 3, A*E := Finset.sum_le_sum (fun r _ => he r)
      _ = _ := by simp [nsmul_eq_mul]; ring
  refine (hybridCharacteristic_selective (fun _ => false) (physicalPrefixMask N m)
    (fun _ h => by cases h) f role β t D' hd' (δ m) ?_ hInf).trans ?_
  · exact div_nonneg (mul_nonneg hA hB) (by positivity)
  · exact mul_le_mul_of_nonneg_left hE (by positivity)

#print axioms physicalPrefix_error
end Green17.PhaseHaar
