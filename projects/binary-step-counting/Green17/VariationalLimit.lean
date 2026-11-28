module
public import Green17.VariationalEnergy
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-! An infimum argument for the characteristic factor that avoids constructing
a Loeb space. Limits of the convex admissible class and its pairwise distances
can be taken before passing to a single countable terminal. -/

public section
open Filter
open scoped BigOperators Topology
namespace Green17

/-- Taking a common filtered limit preserves the exact finite midpoint identity. -/
theorem midpoint_identity_of_tendsto {I : Type*} (F : Filter I) [F.NeBot]
    (Ω : I → Type*) [∀ i, Fintype (Ω i)]
    (w f g h : (i : I) → Ω i → ℝ) (eg eh em D : ℝ)
    (hg : Tendsto (fun i => ∑ x, w i x * (f i x - g i x)^2) F (𝓝 eg))
    (hh : Tendsto (fun i => ∑ x, w i x * (f i x - h i x)^2) F (𝓝 eh))
    (hm : Tendsto (fun i => ∑ x, w i x * (f i x - (g i x + h i x)/2)^2) F (𝓝 em))
    (hd : Tendsto (fun i => ∑ x, w i x * (g i x - h i x)^2) F (𝓝 D)) :
    D = 2 * eg + 2 * eh - 4 * em := by
  have h2 : Tendsto (fun _ : I => (2 : ℝ)) F (𝓝 2) := tendsto_const_nhds
  have h4 : Tendsto (fun _ : I => (4 : ℝ)) F (𝓝 4) := tendsto_const_nhds
  have hr := ((h2.mul hg).add (h2.mul hh)).sub (h4.mul hm)
  have hh' : Tendsto (fun i => ∑ x, w i x * (g i x - h i x)^2) F
      (𝓝 (2 * eg + 2 * eh - 4 * em)) := by
    convert hr using 1
    funext i
    exact energy_midpoint_identity (w i) (f i) (g i) (h i)
  exact tendsto_nhds_unique hd hh'

/-- A limit-level formulation of the fixed-gain obstruction and the Cauchy
estimate. If a residual of size at least `ε` always allows a fixed positive
loss improvement inside the class, near-minimizers have small residuals.
If the midpoint identities hold, the same approximants are pairwise close. -/
theorem exists_near_minimizer_residual_and_distance {A : Type*} [Nonempty A]
    (loss residual : A → ℝ) (sqDist : A → A → ℝ) (mid : A → A → A)
    (hb : BddBelow (Set.range loss))
    (hmid : ∀ a b, sqDist a b = 2 * loss a + 2 * loss b - 4 * loss (mid a b))
    (hgain : ∀ ε : ℝ, 0 < ε → ∃ gain : ℝ, 0 < gain ∧
      ∀ a : A, ε ≤ residual a → ∃ b : A, loss b ≤ loss a - gain) :
    ∀ ε : ℝ, 0 < ε → ∃ a : A,
      loss a < sInf (Set.range loss) + ε ∧ residual a < ε ∧
      ∀ b : A, sqDist a b ≤ 2 * (loss a - sInf (Set.range loss)) +
        2 * (loss b - sInf (Set.range loss)) := by
  intro ε hε
  obtain ⟨gain, hgain0, hstep⟩ := hgain ε hε
  let lo : ℝ := sInf (Set.range loss)
  have hmin (a : A) : lo ≤ loss a := csInf_le hb ⟨a, rfl⟩
  have htarget : lo < lo + min ε gain := by
    linarith [lt_min hε hgain0]
  obtain ⟨x, ⟨a, rfl⟩, ha⟩ := exists_lt_of_csInf_lt
    (Set.range_nonempty loss) htarget
  refine ⟨a, ?_, ?_, ?_⟩
  · linarith [min_le_left ε gain]
  · by_contra! hbad
    obtain ⟨b, hb'⟩ := hstep a hbad
    linarith [hmin b, min_le_right ε gain]
  · intro b
    rw [hmid]
    linarith [hmin (mid a b)]

end Green17
