module
public import Green17.CharacteristicQuantization

/-! Finite shifted rectangular quantization with a distinguished tail cell. -/
public section
open scoped BigOperators
namespace Green17.CharacteristicQuantization
open Classical

@[expose] noncomputable def shiftedBin (o₁ o₂ q : ℝ) (z : ℂ) : ℤ × ℤ :=
  (⌊(z.re-o₁)/q⌋,⌊(z.im-o₂)/q⌋)

@[expose] noncomputable def shiftedBins (M o₁ o₂ q : ℝ) : Finset (ℤ × ℤ) :=
  Finset.Icc ⌊(-M-o₁)/q⌋ ⌊(M-o₁)/q⌋ ×ˢ Finset.Icc ⌊(-M-o₂)/q⌋ ⌊(M-o₂)/q⌋

@[expose] noncomputable def shiftedValue (o₁ o₂ q : ℝ) (j : Option (ℤ × ℤ)) : ℂ :=
  match j with
  | none => 0
  | some ij => ⟨o₁+q*(ij.1 : ℝ),o₂+q*(ij.2 : ℝ)⟩

@[expose] noncomputable def shiftedLabel (M o₁ o₂ q : ℝ) (z : ℂ) : Option (ℤ × ℤ) :=
  if ‖z‖ ≤ M then some (shiftedBin o₁ o₂ q z) else none

theorem shiftedBins_card (M o₁ o₂ q : ℝ) :
    (shiftedBins M o₁ o₂ q).card =
      (⌊(M-o₁)/q⌋+1-⌊(-M-o₁)/q⌋).toNat * (⌊(M-o₂)/q⌋+1-⌊(-M-o₂)/q⌋).toNat := by
  rw [shiftedBins,Finset.card_product,Int.card_Icc,Int.card_Icc]

theorem shiftedBin_mem (M o₁ o₂ q : ℝ) (hq : 0 < q) (z : ℂ) (hz : ‖z‖ ≤ M) :
    shiftedBin o₁ o₂ q z ∈ shiftedBins M o₁ o₂ q := by
  have hr := abs_le.mp ((Complex.abs_re_le_norm z).trans hz)
  have hi := abs_le.mp ((Complex.abs_im_le_norm z).trans hz)
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr
    ⟨Int.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right hr.1 _) hq.le),
      Int.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right hr.2 _) hq.le)⟩,
    Finset.mem_Icc.mpr
    ⟨Int.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right hi.1 _) hq.le),
      Int.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right hi.2 _) hq.le)⟩⟩

@[expose] noncomputable def shiftedFiniteLabel (M o₁ o₂ q : ℝ) (hq : 0 < q) (z : ℂ) :
    Option ↥(shiftedBins M o₁ o₂ q) :=
  if h : ‖z‖ ≤ M then some ⟨shiftedBin o₁ o₂ q z,shiftedBin_mem M o₁ o₂ q hq z h⟩ else none

theorem shiftedFiniteLabel_val (M o₁ o₂ q : ℝ) (hq : 0 < q) (z : ℂ) :
    (shiftedFiniteLabel M o₁ o₂ q hq z).map Subtype.val = shiftedLabel M o₁ o₂ q z := by
  by_cases h : ‖z‖ ≤ M <;> simp [shiftedFiniteLabel,shiftedLabel,h]

theorem shifted_approximation (M o₁ o₂ q : ℝ) (hq : 0 < q) (z : ℂ) :
    ‖clip M z - shiftedValue o₁ o₂ q (shiftedLabel M o₁ o₂ q z)‖ ≤ 2*q := by
  by_cases hz : ‖z‖ ≤ M
  · simp only [clip,shiftedLabel,hz,ite_true,shiftedValue]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    change |z.re-(o₁+q*(⌊(z.re-o₁)/q⌋ : ℤ))| +
      |z.im-(o₂+q*(⌊(z.im-o₂)/q⌋ : ℤ))| ≤ _
    rw [sub_add_eq_sub_sub,sub_add_eq_sub_sub]
    linarith [coord_round_error q (z.re-o₁) hq,coord_round_error q (z.im-o₂) hq]
  · simp [clip,shiftedLabel,hz,shiftedValue,hq.le]

/-- Any real offsets are admissible. The finite-cell witness obtained after
shifting keeps the same L² and correlation bounds as an unshifted grid. -/
theorem shifted_quantized_witness {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1) (R V : Ω → ℂ)
    (B M o₁ o₂ q : ℝ) (hB : 0 ≤ B) (hR : ∀ x, ‖R x‖ ≤ B) (hM : 0 < M)
    (hq : 0 < q) (hq1 : q ≤ 1/2) (hV : energy w V ≤ 1) :
    let b (x : Ω) := shiftedFiniteLabel M o₁ o₂ q hq (V x)
    let Q (x : Ω) := shiftedValue o₁ o₂ q ((b x).map Subtype.val)
    (∀ x, ‖clip M (V x)-Q x‖ ≤ 2*q) ∧ energy w Q ≤ 4 ∧
      ‖corr w R V-corr w R Q‖ ≤ B/M+2*B*q := by
  dsimp only
  let W (x : Ω) := clip M (V x)
  let Q (x : Ω) := shiftedValue o₁ o₂ q ((shiftedFiniteLabel M o₁ o₂ q hq (V x)).map Subtype.val)
  have hqu (x : Ω) : ‖W x-Q x‖ ≤ 2*q := by
    unfold W Q
    rw [shiftedFiniteLabel_val]
    exact shifted_approximation M o₁ o₂ q hq (V x)
  refine ⟨hqu,?_,?_⟩
  · change energy w Q ≤ 4
    have hqW (x : Ω) : ‖Q x‖ ≤ ‖W x‖ + 1 := by
      have h := norm_add_le (W x) (Q x-W x)
      rw [show W x+(Q x-W x)=Q x by ring,norm_sub_rev] at h
      linarith [hqu x]
    have hpt (x : Ω) : ‖Q x‖^2 ≤ 2*‖V x‖^2+2 := by
      have he := (hqW x).trans (add_le_add_left (clip_norm_le M (V x)) 1)
      have he2 := pow_le_pow_left₀ (norm_nonneg _) he 2
      nlinarith [sq_nonneg (‖V x‖-1)]
    calc
      _ ≤ ∑ x, w x * (2*‖V x‖^2+2) := Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (hpt x) (hw x)
      _ = 2*energy w V + 2 := by
        unfold energy
        conv_rhs => rhs; rw [show (2 : ℝ) = (∑ x, w x) * 2 by rw [hw1,one_mul], Finset.sum_mul]
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ _ := by linarith
  · change ‖corr w R V-corr w R Q‖ ≤ _
    have ha := norm_add_le (corr w R V-corr w R W) (corr w R W-corr w R Q)
    rw [show (corr w R V-corr w R W)+(corr w R W-corr w R Q) =
      corr w R V-corr w R Q by ring] at ha
    refine ha.trans (add_le_add (corr_clip_error w hw R V B M hB hR hM hV) ?_)
    refine (corr_error_le w hw R W Q).trans ?_
    calc
      _ ≤ ∑ x, w x * (2*B*q) := by
        apply Finset.sum_le_sum
        intro x _
        rw [mul_assoc,show 2*B*q = B*(2*q) by ring]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hR x) (hqu x) (norm_nonneg _) hB) (hw x)
      _ = _ := by rw [← Finset.sum_mul,hw1,one_mul]

#print axioms shifted_quantized_witness
end Green17.CharacteristicQuantization
