module
public import Green17.HilbertUltraMetric
public import Mathlib.Analysis.SpecificLimits.Basic

/-! For a free ultrafilter on the naturals every vector of the completed
Hilbert ultraproduct has a uniformly bounded coordinate representative. -/
public section
open Filter Set
open scoped Topology
namespace Green17.HilbertUltra

variable (E : ℕ → Type*)
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

theorem familyClass_surjective (U : Ultrafilter ℕ) (hfree : (U : Filter ℕ) ≤ atTop) :
    Function.Surjective (familyClass E U) := by
  classical
  intro v
  let r (k : ℕ) : ℝ := 1/(k+1)
  have hr (k : ℕ) : 0 < r k := by dsimp [r]; positivity
  have hrmono {j k : ℕ} (h : j ≤ k) : r k ≤ r j := by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.succ_le_succ h
  obtain ⟨b,hb⟩ := Classical.axiomOfChoice (fun k : ℕ =>
      Metric.mem_closure_iff.mp (denseRange_familyClass E U v) (r k) (hr k))
  -- Choose one actual bounded representative for each approximant.
  obtain ⟨x,hx⟩ := Classical.axiomOfChoice (fun k => (hb k).1)
  have hnear (k : ℕ) : dist (familyClass E U (x k)) v < r k := by
    rw [hx]
    rw [dist_comm (b k) v]
    exact (hb k).2
  obtain ⟨R0,hR0⟩ := (x 0).property
  let R := max R0 (‖v‖+2)
  let good (i k : ℕ) : Prop := k = 0 ∨
    (‖(x k).val i‖ ≤ R ∧ ∀ j < k, dist ((x k).val i) ((x j).val i) ≤ 3 * r j)
  let cand (i : ℕ) := (Finset.range (i+1)).filter (good i)
  have hnon (i : ℕ) : (cand i).Nonempty := ⟨0,by simp [cand,good]⟩
  let K (i : ℕ) := (cand i).max' (hnon i)
  have hKg (i : ℕ) : good i (K i) :=
    (Finset.mem_filter.mp (Finset.max'_mem (cand i) (hnon i))).2
  have hgood (k : ℕ) : ∀ᶠ i in (U : Filter ℕ), good i k := by
    have hnormlim : ‖familyClass E U (x k)‖ < R := by
      have h1 := norm_le_norm_sub_add (familyClass E U (x k)) v
      rw [← dist_eq_norm] at h1
      have hk := (hnear k).trans_le (hrmono (Nat.zero_le k))
      have hr0 : r 0 = 1 := by simp [r]
      rw [hr0] at hk
      exact (show ‖familyClass E U (x k)‖ < ‖v‖+2 by linarith).trans_le (le_max_right _ _)
    have hdistlim (j : ℕ) (hjk : j < k) :
        dist (familyClass E U (x k)) (familyClass E U (x j)) < 3*r j := by
      have h1 := dist_triangle_right (familyClass E U (x k)) (familyClass E U (x j)) v
      have hj := hnear j
      have hk := (hnear k).trans_le (hrmono hjk.le)
      linarith [hr j]
    have hd : ∀ᶠ i in (U : Filter ℕ), ∀ j ∈ Finset.range k,
        dist ((x k).val i) ((x j).val i) < 3*r j :=
      (eventually_all_finset _).mpr fun j hj =>
        (tendsto_dist_familyClass E U (x k) (x j)).eventually_lt_const
          (hdistlim j (Finset.mem_range.mp hj))
    filter_upwards [(tendsto_norm_familyClass E U (x k)).eventually_lt_const hnormlim,hd] with i hn hd
    exact Or.inr ⟨hn.le,fun j hj => (hd j (Finset.mem_range.mpr hj)).le⟩
  have hK (k : ℕ) : ∀ᶠ i in (U : Filter ℕ), k ≤ K i := by
    filter_upwards [hgood k,hfree (eventually_ge_atTop k)] with i hi hk
    apply (cand i).le_max'
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk),hi⟩
  let y : boundedFamilies E := ⟨fun i => (x (K i)).val i,⟨R,fun i => by
    change ‖(x (K i)).val i‖ ≤ R
    rcases hKg i with h0|h1
    · rw [h0]
      exact (hR0 i).trans (le_max_left _ _)
    · exact h1.1⟩⟩
  refine ⟨y,?_⟩
  have hd (j : ℕ) : dist (familyClass E U y) (familyClass E U (x j)) ≤ 3*r j := by
    apply le_of_tendsto (tendsto_dist_familyClass E U y (x j))
    filter_upwards [hK (j+1)] with i hi
    rcases hKg i with h0|h1
    · omega
    · exact h1.2 j (by omega)
  have ht (j : ℕ) : dist (familyClass E U y) v ≤ 4*r j := by
    calc
      _ ≤ dist (familyClass E U y) (familyClass E U (x j)) +
          dist (familyClass E U (x j)) v := dist_triangle _ _ _
      _ ≤ 4*r j := by linarith [hd j,(hnear j).le]
  have hr0 : Tendsto (fun j => 4 * r j) atTop (𝓝 (0:ℝ)) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (4:ℝ))).mul
      tendsto_one_div_add_atTop_nhds_zero_nat
  exact dist_eq_zero.mp (le_antisymm (ge_of_tendsto' hr0 ht) dist_nonneg)

#print axioms familyClass_surjective
end Green17.HilbertUltra
