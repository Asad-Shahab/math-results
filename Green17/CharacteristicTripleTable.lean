module
public import Green17.CharacteristicCascadeCounting

/-! Continuity of the three-role conditional-mean count in joint cell tables. -/
public section
open scoped BigOperators Topology
namespace Green17.CharacteristicRefinement
open Filter

theorem cell_ratio_mem {p m : ℝ} (hm0 : 0 ≤ m) (hmp : m ≤ p) :
    0 ≤ m/p ∧ m/p ≤ 1 := by
  have hp : 0 ≤ p := hm0.trans hmp
  constructor
  · exact div_nonneg hm0 hp
  rcases hp.eq_or_lt with hz | hp
  · simp [← hz]
  · exact (div_le_one hp).mpr hmp

/-- The zero-mass denominators cause no discontinuity: if a marginal limit
vanishes, its joint triple entry tends to zero as well. -/
theorem tendsto_triple_cell {ι : Type*} {l : Filter ι} [l.NeBot]
    {q : ι → ℝ} {q₀ : ℝ} {p m : Fin 3 → ι → ℝ} {p₀ m₀ : Fin 3 → ℝ}
    (hq : Tendsto q l (𝓝 q₀))
    (hp : ∀ j, Tendsto (p j) l (𝓝 (p₀ j)))
    (hm : ∀ j, Tendsto (m j) l (𝓝 (m₀ j)))
    (hb : ∀ᶠ i in l, 0 ≤ q i ∧ ∀ j, q i ≤ p j i ∧ 0 ≤ m j i ∧ m j i ≤ p j i) :
    Tendsto (fun i => q i * ∏ j : Fin 3, m j i / p j i) l
      (𝓝 (q₀ * ∏ j : Fin 3, m₀ j / p₀ j)) := by
  by_cases hq0 : q₀ = 0
  · subst q₀
    simp only [zero_mul]
    apply squeeze_zero' _ _ hq
    · filter_upwards [hb] with i hi
      exact mul_nonneg hi.1 (Finset.prod_nonneg fun j _ => (cell_ratio_mem (hi.2 j).2.1 (hi.2 j).2.2).1)
    · filter_upwards [hb] with i hi
      apply mul_le_of_le_one_right hi.1
      calc
        _ ≤ ∏ _ : Fin 3, (1 : ℝ) := Finset.prod_le_prod₀
          (fun j _ => (cell_ratio_mem (hi.2 j).2.1 (hi.2 j).2.2).1)
          (fun j _ => (cell_ratio_mem (hi.2 j).2.1 (hi.2 j).2.2).2)
        _ = _ := by simp
  · have hqnonneg : 0 ≤ q₀ :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hq (hb.mono fun _ hi => hi.1)
    have hqpos : 0 < q₀ := lt_of_le_of_ne hqnonneg (Ne.symm hq0)
    have hpos (j : Fin 3) : 0 < p₀ j := hqpos.trans_le
      (le_of_tendsto_of_tendsto hq (hp j) (hb.mono fun _ hi => (hi.2 j).1))
    exact hq.mul (tendsto_finsetProd _ fun j _ => (hm j).div (hp j) (hpos j).ne')

theorem tendsto_triple_table {ι Y : Type*} [Fintype Y] {l : Filter ι} [l.NeBot]
    {q : ι → (Fin 3 → Y) → ℝ} {q₀ : (Fin 3 → Y) → ℝ}
    {p m : ι → Y → ℝ} {p₀ m₀ : Y → ℝ}
    (hq : ∀ a, Tendsto (fun i => q i a) l (𝓝 (q₀ a)))
    (hp : ∀ y, Tendsto (fun i => p i y) l (𝓝 (p₀ y)))
    (hm : ∀ y, Tendsto (fun i => m i y) l (𝓝 (m₀ y)))
    (hb : ∀ a, ∀ᶠ i in l, 0 ≤ q i a ∧
      ∀ j : Fin 3, q i a ≤ p i (a j) ∧ 0 ≤ m i (a j) ∧ m i (a j) ≤ p i (a j)) :
    Tendsto (fun i => ∑ a : Fin 3 → Y, q i a * ∏ j : Fin 3, m i (a j) / p i (a j)) l
      (𝓝 (∑ a : Fin 3 → Y, q₀ a * ∏ j : Fin 3, m₀ (a j) / p₀ (a j))) :=
  tendsto_finsetSum _ fun a _ => tendsto_triple_cell (hq a) (fun j => hp (a j))
    (fun j => hm (a j)) (hb a)

#print axioms tendsto_triple_table
end Green17.CharacteristicRefinement
