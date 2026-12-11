module
public import Green17.SwapBoostNumerics

/-! One dimension-free choice of numerical parameters for the full band
descent. All constants are chosen before the rank horizon. -/
public section
namespace Green17

theorem exists_swap_induction_parameters (a : ℝ) (ha : 0 < a) (ha₁ : a ≤ 1) :
    ∃ ρ C γ : ℝ, ∃ N : ℕ,
      0 < ρ ∧ ρ ≤ 1 ∧ ρ^2 = a/2 ∧ 0 < C ∧ 0 < γ ∧ γ ≤ a ∧
      √γ ≤ ((ρ/1000)^2/48)*ρ ∧ 2 ≤ (N:ℝ)*(γ^2/4) ∧
      0 < 1/C ∧ 1/C ≤ a*((ρ/1000)^2/6)/16 ∧ 1/C ≤ 1/1000 := by
  let ρ := √(a/2)
  let ξ := (ρ/1000)^2/6
  let e := a*ξ/32
  let v := ((ρ/1000)^2/96)*ρ
  let γ := v^2
  have hρ : 0 < ρ := Real.sqrt_pos.mpr (by linarith)
  have hρ₂ : ρ^2 = a/2 := Real.sq_sqrt (by linarith)
  have hρ₁ : ρ ≤ 1 := by nlinarith
  have hξ : 0 < ξ := by positivity
  have hξ₁ : ξ ≤ 1/1000000 := by
    dsimp only [ξ]
    have hh := pow_le_pow_left₀ (by positivity : 0≤ρ/1000)
      (div_le_div_of_nonneg_right hρ₁ (by norm_num : (0:ℝ)≤1000)) 2
    norm_num at hh ⊢
    linarith
  have he : 0 < e := by positivity
  have hv : 0 < v := by positivity
  have hγ : 0 < γ := by positivity
  have hvr : v ≤ ρ := by
    have H : (ρ/1000)^2/96 ≤ 1 := by
      have hh := pow_le_pow_left₀ (by positivity : 0≤ρ/1000)
        (div_le_div_of_nonneg_right hρ₁ (by norm_num : (0:ℝ)≤1000)) 2
      norm_num at hh ⊢
      linarith
    exact mul_le_of_le_one_left hρ.le H
  have hγa : γ ≤ a := by
    change v^2 ≤ a
    have hh := pow_le_pow_left₀ hv.le hvr 2
    rw [hρ₂] at hh
    linarith
  have hcut : √γ ≤ ((ρ/1000)^2/48)*ρ := by
    change √(v^2) ≤ _
    rw [Real.sqrt_sq hv.le]
    dsimp only [v]
    nlinarith [sq_nonneg (ρ/1000),mul_nonneg (sq_nonneg (ρ/1000)) hρ.le]
  obtain ⟨N,hN⟩ := exists_nat_ge ((8:ℝ)/(γ^2))
  have hN' := (div_le_iff₀ (sq_pos_of_pos hγ)).mp hN
  have he₁ : e ≤ (1:ℝ)/1000 := by
    have h := mul_le_mul_of_nonneg_right ha₁ hξ.le
    dsimp only [e]
    nlinarith
  refine ⟨ρ,e⁻¹,γ,N,hρ,hρ₁,hρ₂,inv_pos.mpr he,hγ,hγa,hcut,by linarith,?_,?_,?_⟩
  · simpa [one_div] using he
  · simpa [one_div,e,ξ] using (show a*ξ/32 ≤ a*ξ/16 by linarith [mul_pos ha hξ])
  · simpa [one_div] using he₁

end Green17
#print axioms Green17.exists_swap_induction_parameters
