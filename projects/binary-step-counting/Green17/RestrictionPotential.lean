module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-! Finite section selection by a restriction potential. -/

public section
open scoped BigOperators
namespace Green17
open Classical

/-- A threshold event in a finite probability law has mass at least
the excess of the mean over the threshold divided by a positive upper bound. -/
theorem finite_mass_ge_of_mean_ge {Z : Type*} [Fintype Z]
    (p X : Z → ℝ) {t M d : ℝ}
    (hp : ∀ z, 0 ≤ p z) (hsum : ∑ z, p z = 1)
    (ht : 0 ≤ t) (hM : 0 < M) (hbound : ∀ z, X z ≤ M)
    (hmean : t + d ≤ ∑ z, p z * X z) :
    d / M ≤ ∑ z, if t ≤ X z then p z else 0 := by
  have hpt (z : Z) : p z * X z ≤ p z * t + M * (if t ≤ X z then p z else 0) := by
    split
    · have h₁ := mul_le_mul_of_nonneg_left (hbound z) (hp z)
      have h₂ := mul_nonneg (hp z) ht
      linarith
    · rename_i hz
      have h₁ := mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hz)) (hp z)
      simpa using h₁
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun z _ => hpt z)
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hsum, one_mul] at hh
  exact (div_le_iff₀ hM).2 (by linarith)

/-- The good event keeps the normalized restriction potential within `2δ`
of the starting value and has explicitly bounded energy and probability.

The upper envelope is `(C + 2δ + G / E) B²`, which is valid even when the
threshold potential is negative. -/
theorem restrictionPotential_mass {Z : Type*} [Fintype Z]
    (p e g s : Z → ℝ) (C δ B E G s₀ : ℝ)
    (hp : ∀ z, 0 ≤ p z) (hsum : ∑ z, p z = 1)
    (hC : 0 < C) (hδ : 0 < δ) (hB : 0 < B) (hE : 0 < E) (hG : 0 ≤ G) (hs₀ : 0 ≤ s₀)
    (he : ∀ z, 0 ≤ e z ∧ e z ≤ B^2) (hg : ∀ z, 0 ≤ g z)
    (hs : ∀ z, 0 ≤ s z ∧ s z ≤ e z)
    (hmeanE : ∑ z, p z * e z = E) (hmeanG : ∑ z, p z * g z = G)
    (hmeanS : s₀ ≤ ∑ z, p z * s z) :
    let Φ := (C * s₀ - G) / E
    let K := C + 2*δ + G/E
    δ * E / (K * B^2) ≤
      ∑ z, if Φ - 2*δ ≤ (C * s z - g z) / e z ∧ δ * E / K ≤ e z then p z else 0 := by
  classical
  dsimp only
  let Φ := (C * s₀ - G) / E
  let K := C + 2*δ + G/E
  let X (z : Z) := C * s z - g z - (Φ - 2*δ) * e z
  have hΦ : Φ * E = C * s₀ - G := div_mul_cancel₀ _ hE.ne'
  have hK : 0 < K := by
    have hge : 0 ≤ G/E := div_nonneg hG hE.le
    dsimp [K]
    linarith
  have hΦlower : -G/E ≤ Φ := by
    dsimp [Φ]
    apply (div_le_div_iff_of_pos_right hE).2
    linarith [mul_nonneg hC.le hs₀]
  have hbound (z : Z) : X z ≤ K * e z := by
    have hsz := mul_le_mul_of_nonneg_left (hs z).2 hC.le
    have hez := mul_le_mul_of_nonneg_right hΦlower (he z).1
    simp only [neg_div] at hez
    dsimp [X,K]
    linarith [hg z]
  have hmax (z : Z) : X z ≤ K * B^2 :=
    (hbound z).trans (mul_le_mul_of_nonneg_left (he z).2 hK.le)
  have hmeanEq : (∑ z, p z * X z) =
      C * (∑ z, p z * s z) - G - (Φ - 2*δ) * E := by
    rw [← hmeanG, ← hmeanE]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro z _
    dsimp [X]
    ring
  have hmean : δ*E + δ*E ≤ ∑ z, p z * X z := by
    rw [hmeanEq]
    linarith [mul_le_mul_of_nonneg_left hmeanS hC.le]
  have hgood (z : Z) (hz : δ*E ≤ X z) :
      Φ - 2*δ ≤ (C * s z - g z) / e z ∧ δ * E / K ≤ e z := by
    have hze : δ * E / K ≤ e z :=
      (div_le_iff₀ hK).2 (by simpa [mul_comm] using hz.trans (hbound z))
    have hep : 0 < e z := (div_pos (mul_pos hδ hE) hK).trans_le hze
    refine ⟨(le_div_iff₀ hep).2 ?_, hze⟩
    dsimp [X] at hz
    linarith [mul_nonneg hδ.le hE.le]
  calc
    _ ≤ ∑ z, if δ*E ≤ X z then p z else 0 :=
      finite_mass_ge_of_mean_ge p X hp hsum (mul_nonneg hδ.le hE.le)
        (mul_pos hK (sq_pos_of_pos hB)) hmax hmean
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro z _
      by_cases hz : δ*E ≤ X z
      · simp [hz,hgood z hz,Φ,K]
      · simp only [ite_eq_right hz]
        split
        · exact hp z
        · exact le_rfl

/-- A good section of positive probability exists. This form is useful
when only one branch of the restriction process needs to be followed. -/
theorem restrictionPotential_exists {Z : Type*} [Fintype Z]
    (p e g s : Z → ℝ) (C δ B E G s₀ : ℝ)
    (hp : ∀ z, 0 ≤ p z) (hsum : ∑ z, p z = 1)
    (hC : 0 < C) (hδ : 0 < δ) (hB : 0 < B) (hE : 0 < E) (hG : 0 ≤ G) (hs₀ : 0 ≤ s₀)
    (he : ∀ z, 0 ≤ e z ∧ e z ≤ B^2) (hg : ∀ z, 0 ≤ g z)
    (hs : ∀ z, 0 ≤ s z ∧ s z ≤ e z)
    (hmeanE : ∑ z, p z * e z = E) (hmeanG : ∑ z, p z * g z = G)
    (hmeanS : s₀ ≤ ∑ z, p z * s z) :
    let Φ := (C * s₀ - G) / E
    let K := C + 2*δ + G/E
    ∃ z, 0 < p z ∧ Φ - 2*δ ≤ (C * s z - g z) / e z ∧ δ * E / K ≤ e z := by
  classical
  dsimp only
  let good (z : Z) : Prop := (C * s₀ - G) / E - 2*δ ≤ (C * s z - g z) / e z ∧
    δ * E / (C + 2*δ + G/E) ≤ e z
  change ∃ z, 0 < p z ∧ good z
  have hmass := restrictionPotential_mass p e g s C δ B E G s₀ hp hsum hC hδ hB hE hG hs₀
    he hg hs hmeanE hmeanG hmeanS
  change δ * E / ((C + 2*δ + G/E) * B^2) ≤ ∑ z, if good z then p z else 0 at hmass
  have hpos : 0 < δ * E / ((C + 2*δ + G/E) * B^2) := by
    have hn := div_nonneg hG hE.le
    exact div_pos (mul_pos hδ hE) (mul_pos (by linarith) (sq_pos_of_pos hB))
  by_contra hn
  have hz (z : Z) : (if good z then p z else 0) ≤ 0 := by
    by_cases hb : good z
    · have hpz : ¬ 0 < p z := fun h => hn ⟨z,h,hb⟩
      simpa [hb] using le_of_not_gt hpz
    · simp [hb]
  have hle : (∑ z, if good z then p z else 0) ≤ 0 := Finset.sum_nonpos (fun z _ => hz z)
  exact (not_le_of_gt hpos) (hmass.trans hle)

end Green17
