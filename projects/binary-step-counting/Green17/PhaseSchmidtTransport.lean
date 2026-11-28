module
public import Green17.LowResidualPhaseGain
public import Green17.PhaseProbeBounds

/-! Normalize a selected right phase probe and retain its exact
pointwise column extraction from the full, untruncated matrix. -/
public section
open scoped BigOperators
namespace Green17

theorem phaseSchmidt_column {A B K : Type*} [Fintype A] [Fintype K] [DecidableEq K]
    (u : A → ℝ) (F : A → B → ℂ) (a : K → A → ℂ) (b : K → B → ℂ)
    (c : K → ℝ) (T : Finset K) (β : ↥T → ℂ)
    (ha : ∀ i j, finiteWeightedInner u (a i) (a j) = if i = j then 1 else 0)
    (hF : ∀ x y, F x y = ∑ i, (c i : ℂ) * (a i x * b i y)) (z : B) :
    finiteWeightedInner u (fun x => F x z)
      (fun x => ∑ i : ↥T, (((√(Fintype.card (↥T) : ℝ))⁻¹ : ℝ):ℂ) * star (β i) * a i.val x) =
    (((√(Fintype.card (↥T) : ℝ))⁻¹ : ℝ):ℂ) *
      (∑ i : ↥T, ((c i.val : ℂ)*β i)*b i.val z) := by
  rw [finiteWeightedInner_sum_right]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [schmidt_exact_column_component u F a b c ha hF i.val z]
  have hstar (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
  simp only [star_mul,star_star,hstar]
  ring

theorem normalize_phaseSchmidt_column {A J S K : Type*}
    [Fintype A] [Fintype J] [DecidableEq J] [Fintype S]
    [Fintype K] [DecidableEq K]
    (u : A → ℝ) (v : J → S → ℝ) (F : A → (J → S) → ℂ)
    (a : K → A → ℂ) (b : K → (J → S) → ℂ) (c : K → ℝ)
    (T : Finset K) [Nonempty (↥T)] (β : ↥T → ℂ) (ρ M Q : ℝ)
    (hv : ∀ i x, 0 ≤ v i x) (hρ : 0 < ρ) (hM : 0 ≤ M)
    (ha : ∀ i j, finiteWeightedInner u (a i) (a j) = if i = j then 1 else 0)
    (hb : ∀ i j, finiteWeightedInner (fun x : J → S => ∏ k, v k (x k)) (b i) (b j) =
      if i = j then 1 else 0)
    (hc : ∀ i, 0 < c i) (hβ : ∀ i, ‖β i‖ = 1)
    (hc₁ : ∑ i : ↥T, c i.val^2 ≤ 1)
    (hBound : ∀ (i : ↥T) x, ‖b i.val x‖ ≤ M/c i.val)
    (hF : ∀ x y, F x y = ∑ i, (c i : ℂ) * (a i x * b i y))
    (hQ : ρ^4 ≤ Q)
    (hgain : let H (x : J → S) := ∑ i : ↥T, ((c i.val:ℂ)*β i)*b i.val x
      Q ≤ wordSwapEnergy v H H) :
    ∃ (G : A → ℂ) (H : (J → S) → ℂ) (d : ℝ),
      (∑ x, u x * ‖G x‖^2) = 1 ∧ wordL2Energy v H = 1 ∧
      Q ≤ wordSwapEnergy v H H ∧
      (∀ x, ‖H x‖ ≤ (Fintype.card (↥T) : ℝ)*M/ρ) ∧
      ρ/√(Fintype.card (↥T) : ℝ) ≤ d ∧
      ∀ y, finiteWeightedInner u (fun x => F x y) G = (d : ℂ)*H y := by
  classical
  let n : ℝ := Fintype.card (↥T)
  let G (x : A) := ∑ i : ↥T, (((√n)⁻¹ : ℝ):ℂ)*star (β i)*a i.val x
  let H (x : J → S) := ∑ i : ↥T, ((c i.val:ℂ)*β i)*b i.val x
  have ha' (i j : ↥T) : finiteWeightedInner u (a i.val) (a j.val) = if i=j then 1 else 0 := by
    by_cases he : i.val = j.val
    · have h : i = j := Subtype.ext he
      simpa [he,h] using ha i.val j.val
    · have h : i ≠ j := fun h => he (congrArg Subtype.val h)
      simpa [he,h] using ha i.val j.val
  have hb' (i j : ↥T) : finiteWeightedInner (fun x : J → S => ∏ k, v k (x k)) (b i.val) (b j.val) =
      if i=j then 1 else 0 := by
    by_cases he : i.val = j.val
    · have h : i = j := Subtype.ext he
      simpa [he,h] using hb i.val j.val
    · have h : i ≠ j := fun h => he (congrArg Subtype.val h)
      simpa [he,h] using hb i.val j.val
  let E : ℝ := wordL2Energy v H
  let s := √E
  have hh := retained_phase_right_bounds (fun x : J → S => ∏ k, v k (x k))
    (fun i : ↥T => b i.val) (fun i => c i.val) β M hb' (fun i => hc i.val) hβ hc₁ hBound
  have hE₁ : E ≤ 1 := hh.1
  have hn : 0 < n := by
    dsimp only [n]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (↥T))
  have hE₀ : 0 ≤ E := wordL2Energy_nonneg v H hv
  have hs₂ : s^2 = E := Real.sq_sqrt hE₀
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hES : wordSwapEnergy v H H ≤ E^2 := by
    simpa only [E,wordL2Energy,pow_two] using wordSwapEnergy_le_norm_products v H H hv
  have hsρ : ρ ≤ s := by
    apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) hs₀
    calc
      ρ^4 ≤ wordSwapEnergy v H H := hQ.trans hgain
      _ ≤ E^2 := hES
      _ = s^4 := by rw [← hs₂]; ring
  have hs : 0 < s := hρ.trans_le hsρ
  have hs₁ : s ≤ 1 := by nlinarith
  let H' (x : J → S) := ((s⁻¹ : ℝ):ℂ)*H x
  have hG : (∑ x, u x * ‖G x‖^2) = 1 := by
    let Amax := ∑ x : A, ∑ i : ↥T, ‖a i.val x‖
    have hmax : ∀ i : ↥T, ∀ x, ‖a i.val x‖ ≤ Amax := by
      intro i x
      exact (Finset.single_le_sum (fun j _ => norm_nonneg (a j.val x)) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (fun y _ => Finset.sum_nonneg fun j _ => norm_nonneg (a j.val y))
          (Finset.mem_univ x))
    exact (retained_phase_left_bounds u (fun i : ↥T => a i.val) β Amax ha' hβ
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) hmax).1
  refine ⟨G,H',s/√n,hG,?_,?_,?_,?_,?_⟩
  · change wordL2Energy v (fun x => ((s⁻¹ : ℝ):ℂ)*H x) = 1
    rw [wordL2Energy_scale]
    change s⁻¹ ^ 2 * E = 1
    rw [← hs₂, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hs.ne')]
  · change Q ≤ wordSwapEnergy v (fun x => ((s⁻¹ : ℝ):ℂ)*H x) (fun x => ((s⁻¹ : ℝ):ℂ)*H x)
    rw [wordSwapEnergy_scale]
    have hInv : 1 ≤ s⁻¹ ^ 4 := by
      simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (one_le_inv₀ hs |>.2 hs₁) 4
    exact hgain.trans (le_mul_of_one_le_left (wordSwapEnergy_nonneg v _ _ hv) hInv)
  · intro x
    change ‖((s⁻¹ : ℝ):ℂ)*H x‖ ≤ n*M/ρ
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hs.le)]
    calc
      _ ≤ s⁻¹*(n*M) := mul_le_mul_of_nonneg_left (hh.2 x) (inv_nonneg.mpr hs.le)
      _ = (n*M)/s := by ring
      _ ≤ (n*M)/ρ := div_le_div_of_nonneg_left (mul_nonneg hn.le hM) hρ hsρ
  · exact div_le_div_of_nonneg_right hsρ (Real.sqrt_nonneg _)
  · intro y
    rw [phaseSchmidt_column u F a b c T β ha hF y]
    change (((√n)⁻¹ : ℝ):ℂ) * H y = _
    unfold H'
    push_cast
    field_simp [hs.ne',ne_of_gt (Real.sqrt_pos.mpr hn)]

end Green17
#print axioms Green17.phaseSchmidt_column
#print axioms Green17.normalize_phaseSchmidt_column
