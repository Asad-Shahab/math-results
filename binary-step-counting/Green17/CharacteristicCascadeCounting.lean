module
public import Green17.CharacteristicLimitCascade
public import Green17.TernaryCharacteristicFinite

/-! Cyclic replacement and convergence of all three roles along the cascade. -/
public section
open scoped Topology BigOperators
namespace Green17.CharacteristicRefinement
open Green17 Filter FiniteFactorEnergy

@[expose] noncomputable def levelApproximation {ι : Type} {n : ι → ℕ}
    (mark : ∀ i, TWord (n i) → Bool) (A : CharacteristicLevel n)
    (i : ι) (x : TWord (n i)) : ℂ :=
  (cellMean (tensorWordMass ternaryNoiseWeight)
    (fun y => if mark i y then 1 else 0) (A.label i) (A.label i x) : ℝ)

@[expose] noncomputable def selfTernaryCorr {n : ℕ} (f : TWord n → ℂ) : ℂ :=
  tensorCorr ternaryBaseMass f f f

/-- Characteristic middle control gives actual telescoping control of the
entire three-term count, using the exact cyclic ternary law. -/
theorem characteristicCascade_counting_close {ι : Type} (U : Ultrafilter ι) (n : ι → ℕ)
    (mark : ∀ i, TWord (n i) → Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
    (base : CharacteristicLevel n) (k : ℕ) :
    ∀ᶠ i in (U : Filter ι), ‖selfTernaryCorr (fun x : TWord (n i) => if mark i x then 1 else 0) -
      selfTernaryCorr (levelApproximation mark (characteristicCascade U n mark ε hε base (k+1)) i)‖ ≤
      3*ε k := by
  filter_upwards [characteristicCascade_good U n mark ε hε base k] with i hi
  let A := characteristicCascade U n mark ε hε base (k+1)
  let f (x : TWord (n i)) : ℝ := if mark i x then 1 else 0
  let w := tensorWordMass (n := n i) ternaryNoiseWeight
  have hw := (ternaryWordMass_mem (n i)).1
  have hf0 (x : TWord (n i)) : 0 ≤ f x := by unfold f; split <;> norm_num
  have hf1 (x : TWord (n i)) : f x ≤ 1 := by unfold f; split <;> norm_num
  have hg (x : TWord (n i)) : ‖levelApproximation mark A i x‖ ≤ 1 := by
    change ‖(cellMean w f (A.label i) (A.label i x) : ℂ)‖ ≤ 1
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (cellMean_nonneg w f _ _ hw hf0)]
    exact cellMean_le_one w f _ _ hw hf1
  change ‖tensorCorr ternaryBaseMass (fun x => if mark i x then 1 else 0)
      (fun x => if mark i x then 1 else 0) (fun x => if mark i x then 1 else 0) -
    tensorCorr ternaryBaseMass (levelApproximation mark A i) (levelApproximation mark A i)
      (levelApproximation mark A i)‖ ≤ _
  apply ternary_replace_three_roles _ _ _ (fun x => by split <;> simp) hg
  intro B C hB hC
  have ht := (hi B C hB hC).le
  convert ht using 3
  funext x
  unfold residual levelApproximation
  rw [Complex.ofReal_sub]
  by_cases h : mark i x = true <;> simp [h,A]

/-- Limit stage counts approach the original limit count whenever tolerances
vanish. This is independent of how their compatible limit laws are modeled. -/
theorem characteristicCascade_counting_limit {ι : Type} (U : Ultrafilter ι) (n : ι → ℕ)
    (mark : ∀ i, TWord (n i) → Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
    (base : CharacteristicLevel n) (c : ℂ) (m : ℕ → ℂ)
    (hzero : Tendsto ε atTop (𝓝 0))
    (hc : Tendsto (fun i => selfTernaryCorr (fun x : TWord (n i) =>
      if mark i x then 1 else 0)) (U : Filter ι) (𝓝 c))
    (hm : ∀ k, Tendsto (fun i => selfTernaryCorr
      (levelApproximation mark (characteristicCascade U n mark ε hε base (k+1)) i))
      (U : Filter ι) (𝓝 (m k))) :
    Tendsto m atTop (𝓝 c) := by
  have hclose (k : ℕ) : ‖c-m k‖ ≤ 3*ε k :=
    le_of_tendsto_of_tendsto ((hc.sub (hm k)).norm) tendsto_const_nhds
      (characteristicCascade_counting_close U n mark ε hε base k)
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hT : Tendsto (fun k => 3*ε k) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (3 : ℝ))).mul hzero
  apply squeeze_zero' (.of_forall fun k => dist_nonneg (x := m k) (y := c)) _ hT
  exact .of_forall fun k => by rw [dist_comm,dist_eq_norm]; exact hclose k

#print axioms characteristicCascade_counting_close
#print axioms characteristicCascade_counting_limit
end Green17.CharacteristicRefinement
