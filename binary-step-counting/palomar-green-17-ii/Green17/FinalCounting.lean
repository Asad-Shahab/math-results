module
public import Green17.TernaryUltrafilterPositivity
public import Green17.ExactCountingBridge

public section
open Filter
open scoped Topology
namespace Green17
open PhaseHaar CharacteristicRefinement

theorem diagonalIncludedSupersaturation : DiagonalIncludedSupersaturation := by
  by_contra h
  obtain ⟨α,hα,N,hN,A,hBad⟩ := bad_sequence_of_not_diagonalIncluded h
  let d (i : ℕ) := N (i+1)
  let sets (i : ℕ) := A (i+1)
  let V : Ultrafilter ℕ := Ultrafilter.of (atTop : Filter ℕ)
  have hV : (V : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hd (i : ℕ) : 0 < d i := (Nat.zero_lt_succ i).trans_le (hN (i+1))
  have hg : Tendsto d atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop k] with i hi
    exact hi.trans ((Nat.le_succ i).trans (hN (i+1)))
  let mark (i : ℕ) := markF3 (sets i)
  have hDense : ∀ᶠ i in (V : Filter ℕ), α ≤
      ∑ x : TWord (d i), if mark i x then tensorWordMass ternaryNoiseWeight x else 0 := by
    apply Filter.Eventually.of_forall
    intro i
    change α ≤ ∑ x : TWord (d i), if markF3 (sets i) x then _ else 0
    rw [markF3_density]
    exact (le_div_iff₀ (by positivity : 0 < (3 : ℝ)^d i)).mpr (hBad (i+1)).1
  let f (i : ℕ) := (numRestrictedAPsWithDiagonal (sets i) : ℝ) / (6 : ℝ)^d i
  have hUpper (i : ℕ) : f i ≤ 1 / (((i+1 : ℕ) : ℝ)+1) :=
    ((div_lt_iff₀ (by positivity : 0 < (6 : ℝ)^d i)).mpr (hBad (i+1)).2).le
  have hPos (i : ℕ) : 0 ≤ f i := by unfold f; positivity
  have hSmall : Tendsto (fun i : ℕ => 1 / (((i+1 : ℕ) : ℝ)+1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat).comp (tendsto_add_atTop_nat 1)
  have hFin : Tendsto f atTop (𝓝 0) := squeeze_zero hPos hUpper hSmall
  have hCorr : Tendsto (fun i => selfTernaryCorr (fun x : TWord (d i) => if mark i x then 1 else 0))
      (V : Filter ℕ) (𝓝 0) := by
    have H := (Complex.continuous_ofReal.tendsto 0).comp (hFin.mono_left hV)
    rw [Complex.ofReal_zero] at H
    exact H.congr' (.of_forall fun i => (selfTernaryCorr_markF3 (sets i)).symm)
  have hh := ternaryUltrafilter_positive d V hd hV (hg.mono_left hV) mark α hα hDense 0 hCorr
  simpa using hh

theorem fixedDensityCounting : CountingClaim :=
  countingClaim_of_diagonalIncluded diagonalIncludedSupersaturation

#print axioms fixedDensityCounting
end Green17
