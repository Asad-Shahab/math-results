module
public import Green17.CharacteristicRefinement
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! Conditional-mean energy is continuous in finite mass/moment tables, even at zero cells. -/
public section
open scoped BigOperators Topology
namespace Green17.CharacteristicRefinement
open Filter FiniteFactorEnergy
open Classical

@[expose] noncomputable def cellMoment {X Y : Type*} [Fintype X]
    (w f : X → ℝ) (a : X → Y) (y : Y) : ℝ :=
  ∑ x, if a x = y then w x*f x else 0

theorem cellMoment_mem {X Y : Type*} [Fintype X] (w f : X → ℝ) (a : X → Y)
    (hw : ∀ x, 0 ≤ w x) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) (y : Y) :
    0 ≤ cellMoment w f a y ∧ cellMoment w f a y ≤ cellMass w a y := by
  constructor
  · exact Finset.sum_nonneg fun x _ => by
      split <;> simp [mul_nonneg (hw x) (hf0 x)]
  · apply Finset.sum_le_sum
    intro x _
    split <;> simp [mul_le_of_le_one_right (hw x) (hf1 x)]

/-- The energy is the sum of squared moments divided by cell masses, using
real division at zero. This convention correctly assigns zero energy to empty cells. -/
theorem factorEnergy_eq_moment_table {X Y : Type*} [Fintype X] [Fintype Y]
    (w f : X → ℝ) (a : X → Y) (hw : ∀ x, 0 ≤ w x) :
    factorEnergy w f a = ∑ y, (cellMoment w f a y)^2 / cellMass w a y := by
  let G := cellMean w f a
  have hz := residual_orthogonal w f a G hw
  have h₁ : factorEnergy w f a = ∑ x, w x*f x*G (a x) := by
    unfold factorEnergy
    have hh : (∑ x, w x * (f x-G (a x)) * G (a x)) =
        (∑ x, w x*f x*G (a x)) - (∑ x, w x*(G (a x))^2) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hh] at hz
    exact (sub_eq_zero.mp hz).symm
  rw [h₁]
  calc
    _ = ∑ x, ∑ y : Y, if a x = y then w x*f x*G y else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      simp [Finset.sum_ite_eq]
    _ = ∑ y, (cellMoment w f a y)^2 / cellMass w a y := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      have hs : (∑ x, if a x = y then w x*f x*G y else 0) = cellMoment w f a y * G y := by
        unfold cellMoment
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x _
        by_cases h : a x = y <;> simp [h]
      rw [hs]
      change cellMoment w f a y * (cellMoment w f a y / cellMass w a y) = _
      rw [← mul_div_assoc,pow_two]

theorem cell_table_energy_mem {p m : ℝ} (h₀ : 0 ≤ m) (hm : m ≤ p) :
    0 ≤ m^2/p ∧ m^2/p ≤ p := by
  have hp : 0 ≤ p := h₀.trans hm
  refine ⟨div_nonneg (sq_nonneg _) hp,?_⟩
  rcases hp.eq_or_lt with hz | hz
  · simp [← hz]
  · exact (div_le_iff₀ hz).mpr ((pow_le_pow_left₀ h₀ hm 2).trans_eq (pow_two _))

/-- The apparent singularity at a zero cell is removable because
(0 \le m_i \le p_i) forces its energy contribution to be at most (p_i). -/
theorem tendsto_cell_table_energy {ι : Type*} {l : Filter ι}
    {p m : ι → ℝ} {p₀ m₀ : ℝ}
    (hp : Tendsto p l (𝓝 p₀)) (hm : Tendsto m l (𝓝 m₀))
    (hbounds : ∀ᶠ i in l, 0 ≤ m i ∧ m i ≤ p i) :
    Tendsto (fun i => (m i)^2/(p i)) l (𝓝 (m₀^2/p₀)) := by
  by_cases hzero : p₀ = 0
  · subst p₀
    simp only [div_zero]
    apply squeeze_zero' _ _ hp
    · exact hbounds.mono fun i h => (cell_table_energy_mem h.1 h.2).1
    · exact hbounds.mono fun i h => (cell_table_energy_mem h.1 h.2).2
  · exact (hm.pow 2).div hp hzero

theorem tendsto_finite_table_energy {ι Y : Type*} [Fintype Y] {l : Filter ι}
    {p m : ι → Y → ℝ} {p₀ m₀ : Y → ℝ}
    (hp : ∀ y, Tendsto (fun i => p i y) l (𝓝 (p₀ y)))
    (hm : ∀ y, Tendsto (fun i => m i y) l (𝓝 (m₀ y)))
    (hbound : ∀ y, ∀ᶠ i in l, 0 ≤ m i y ∧ m i y ≤ p i y) :
    Tendsto (fun i => ∑ y, (m i y)^2/(p i y)) l (𝓝 (∑ y, (m₀ y)^2/(p₀ y))) :=
  tendsto_finsetSum _ fun y _ => tendsto_cell_table_energy (hp y) (hm y) (hbound y)

/-- Exact convergence of empirical conditional-mean energies from convergence
of masses and target moments in every cell of a uniformly finite partition. -/
theorem tendsto_factorEnergy_of_tables {ι Y : Type*} [Fintype Y] {l : Filter ι}
    {X : ι → Type*} [∀ i, Fintype (X i)]
    (w f : ∀ i, X i → ℝ) (a : ∀ i, X i → Y)
    (hw : ∀ i x, 0 ≤ w i x) (hf0 : ∀ i x, 0 ≤ f i x) (hf1 : ∀ i x, f i x ≤ 1)
    (p₀ m₀ : Y → ℝ)
    (hp : ∀ y, Tendsto (fun i => cellMass (w i) (a i) y) l (𝓝 (p₀ y)))
    (hm : ∀ y, Tendsto (fun i => cellMoment (w i) (f i) (a i) y) l (𝓝 (m₀ y))) :
    Tendsto (fun i => factorEnergy (w i) (f i) (a i)) l (𝓝 (∑ y, (m₀ y)^2/(p₀ y))) := by
  simpa only [factorEnergy_eq_moment_table _ _ _ (hw _)] using
    (tendsto_finite_table_energy hp hm (fun y => Filter.Eventually.of_forall
      (fun i => cellMoment_mem _ _ _ (hw i) (hf0 i) (hf1 i) y)))

#print axioms tendsto_factorEnergy_of_tables
end Green17.CharacteristicRefinement
