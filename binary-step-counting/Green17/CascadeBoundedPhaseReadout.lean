module
public import Green17.CascadePhasePathReadout

public section
open Filter MeasureTheory
open scoped Topology ENNReal
namespace Green17.PhaseHaar
open Green17 CharacteristicRefinement

variable (N : ℕ → ℕ) (U : Ultrafilter ℕ)
variable (mark : ∀ i, TWord (N i) → Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
variable (base : CharacteristicLevel N)
local notation "J" => CascadeWitnessIndex U N mark ε hε base
local notation "K" => PhaseObservationIndex J × Fin 3
variable (r : ScalarPhaseArray N →+ boundedPhaseSubgroup N (U : Filter ℕ))
local notation "Φ" => CascadeCompPhase N U mark ε hε base r
local notation "S" => (Φ × (Fin 3 → Bool)) × (K → ℂ)

/-- A common subsequence of degree truncations recovers each bounded phase in
all three roles of the actual weak law. -/
theorem exists_cascadeBoundedPhaseReadout
    (ν : ProbabilityMeasure S)
    (hν : Tendsto (cascadeJointEmpirical N U mark ε hε base r) (U : Filter ℕ) (𝓝 ν)) :
    ∃ d : J → ℕ → ℕ, ∀ᵐ z : S ∂(ν : Measure S), ∀ (j : J) (a : Fin 3),
      complexPathLimit (fun m => z.2 (.inr (j,d j m),a)) = z.2 (.inl (.inr j),a) := by
  have H (j : J) := cascadeBoundedPhaseApproxDist_limit N U mark ε hε base r ν hν j
  choose B hB hE using H
  let A (j : J) := (2*Real.pi)^2 * B j
  let w (m : ℕ) := (1/2 : ℝ)^m
  have hw (m : ℕ) : 0 < w m := by unfold w; positivity
  have hd (j : J) (m : ℕ) : ∃ d : ℕ, Real.sqrt (A j / ((d : ℝ)+1)) ≤ w m := by
    obtain ⟨d,hd⟩ := exists_nat_gt (A j / (w m)^2)
    refine ⟨d,(Real.sqrt_le_iff).mpr ⟨(hw m).le,?_⟩⟩
    apply (div_le_iff₀ (by positivity : 0 < (d : ℝ)+1)).mpr
    have H := (div_lt_iff₀ (sq_pos_of_pos (hw m))).mp hd
    nlinarith [sq_nonneg (w m)]
  choose d hd using hd
  refine ⟨d,?_⟩
  simp only [ae_all_iff]
  intro j a
  let f (m : ℕ) (z : S) := z.2 (.inr (j,d j m),a)
  let g (z : S) := z.2 (.inl (.inr j),a)
  have hm (m : ℕ) : Measurable (f m) := (measurable_pi_apply _).comp measurable_snd
  have hg : Measurable g := (measurable_pi_apply _).comp measurable_snd
  have hT (m : ℕ) : (∫ x, min 1 (dist (g x) (f m x)) ∂(ν : Measure S)) ≤ w m :=
    (hE j (d j m) a).trans (hd j m)
  apply ae_complexPathLimit_of_summable_clipped (ν : Measure S) f g hm hg
  have hsum : (∑' m, ENNReal.ofReal (w m)) ≠ ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => (hw m).le)
      (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num))]
    exact ENNReal.ofReal_ne_top
  exact ne_of_lt ((ENNReal.tsum_le_tsum fun m => ENNReal.ofReal_le_ofReal (hT m)).trans_lt hsum.lt_top)

#print axioms exists_cascadeBoundedPhaseReadout
end Green17.PhaseHaar
