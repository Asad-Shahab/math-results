module
public import Green17.PhaseWitnessNested
public import Green17.TernaryNoiseModes
public import Green17.BernoulliDegree

/-! The ordinary noise stability of a phase-modulated word is the average
squared conditional mean after Bernoulli restrictions. -/
public section
open scoped BigOperators
namespace Green17
namespace PhaseModulatedStability
open Classical

variable {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]

@[expose] noncomputable def modulate (f : (I → S) → ℂ) (G : I → S → ℂ) (x : I → S) : ℂ :=
  f x * star (wordProductTest G x)

@[expose] noncomputable def exteriorMean (m : Finset I) (w : I → S → ℝ)
    (f : (I → S) → ℂ) (z : {i : I // i ∉ m} → S) : ℂ :=
  ∑ x : m → S, (maskWeight m w x : ℂ) * splitFn m f x z

@[expose] noncomputable def exteriorEnergy (m : Finset I) (w : I → S → ℝ)
    (f : (I → S) → ℂ) : ℝ :=
    ∑ z : {i : I // i ∉ m} → S, outsideWeight m w z * ‖exteriorMean m w f z‖^2

omit [Fintype S] in
theorem maskWords_split_product (m : Finset I) (G : I → S → ℂ)
    (x : m → S) (z : {i : I // i ∉ m} → S) :
    wordProductTest G ((maskWords m).symm (x,z)) =
      wordProductTest (fun i : m => G i.val) x * (∏ i, G i.val (z i)) := by
  unfold wordProductTest
  rw [← Fintype.prod_subtype_mul_prod_subtype (· ∈ m)
    (fun i => G i ((maskWords m).symm (x,z) i))]
  congr 1 <;> exact Finset.prod_congr (Finset.ext fun i => by simp) (fun i _ => by
    change G i.val (if h : i.val ∈ m then x ⟨i.val,h⟩ else z ⟨i.val,h⟩) = _
    simp [i.property])

/-- Modulation on the exterior introduces only a unit scalar. Hence each
exterior conditional mean recovers the absolute fixed-phase overlap. -/
theorem exteriorMean_modulate_norm (m : Finset I) (w : I → S → ℝ)
    (f : (I → S) → ℂ) (G : I → S → ℂ) (z : {i : I // i ∉ m} → S)
    (hG : ∀ i a, ‖G i a‖ = 1) :
    ‖exteriorMean m w (modulate f G) z‖ =
      phaseFreezeScore m w f G z := by
  let c := ∏ i, G i.val (z i)
  have hc : ‖c‖ = 1 := by simp [c,norm_prod,hG]
  have he : exteriorMean m w (modulate f G) z = star c *
      finiteWeightedInner (maskWeight m w) (freezeOutside m f z) (wordProductTest (fun i : m => G i.val)) := by
    unfold exteriorMean finiteWeightedInner
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    change (maskWeight m w x : ℂ) * (f ((maskWords m).symm (x,z)) *
      star (wordProductTest G ((maskWords m).symm (x,z)))) = _
    rw [maskWords_split_product m G,star_mul]
    change _ = star c * ((maskWeight m w x : ℂ) *
      (f ((maskWords m).symm (x,z)) * star (wordProductTest (fun i : m => G i.val) x)))
    dsimp only [c]
    ring
  rw [he,norm_mul,norm_star,hc,one_mul,phaseFreezeScore]

theorem exteriorEnergy_modulate (m : Finset I) (w : I → S → ℝ)
    (f : (I → S) → ℂ) (G : I → S → ℂ) (hG : ∀ i a, ‖G i a‖ = 1) :
    exteriorEnergy m w (modulate f G) =
      ∑ z : {i : I // i ∉ m} → S, outsideWeight m w z *
        (phaseSliceScore (fun i => i ∈ m) w f G z)^2 := by
  unfold exteriorEnergy
  simp only [exteriorMean_modulate_norm m w f G _ hG,phaseSliceScore_finite_eq]


@[expose] noncomputable def fullWeight (w : I → S → ℝ) (x : I → S) : ℝ :=
  ∏ i, w i (x i)

@[expose] noncomputable def fixedCopyKernel (m : Finset I) (w : I → S → ℝ) (x y : I → S) : ℝ :=
  ∏ i, if i ∈ m then w i (y i) else if x i = y i then 1 else 0

omit [Fintype S] in
theorem fixedCopyKernel_split (m : Finset I) (w : I → S → ℝ) (x y : I → S) :
    fixedCopyKernel m w x y =
      if (maskWords m x).2 = (maskWords m y).2 then maskWeight m w (maskWords m y).1 else 0 := by
  let F (i : I) : ℝ := if i ∈ m then w i (y i) else if x i = y i then 1 else 0
  change (∏ i, F i) = _
  rw [← Fintype.prod_subtype_mul_prod_subtype (· ∈ m) F]
  have h₁ : (∏ i : {i : I // i ∈ m}, F i.val) = maskWeight m w (maskWords m y).1 := by
    unfold maskWeight
    exact Finset.prod_congr (Finset.ext fun i => by simp) (fun i _ => by simp [F, i.property,maskWords])
  have h₂ : (∏ i : {i : I // i ∉ m}, F i.val) =
      if (maskWords m x).2 = (maskWords m y).2 then 1 else 0 := by
    by_cases h : (maskWords m x).2 = (maskWords m y).2
    · simp only [h, ite_true]
      apply Finset.prod_eq_one
      intro i _
      have hi := congrFun h i
      change x i.val = y i.val at hi
      simp [F,i.property,hi]
    · rw [ite_eq_right h]
      simp only [funext_iff, not_forall] at h
      obtain ⟨i, hi⟩ := h
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      change x i.val ≠ y i.val at hi
      simp [F,i.property,hi]
  calc
    _ = maskWeight m w (maskWords m y).1 *
        (if (maskWords m x).2 = (maskWords m y).2 then 1 else 0) := by
      congr 1
      · exact (Finset.prod_congr (Finset.ext fun i => by simp) (fun i _ => rfl)).trans h₁
    _ = _ := by split <;> simp

/-- The exact fixed-mask two-copy identity. The second word independently
resamples the free coordinates and agrees on all frozen coordinates. -/
theorem exteriorEnergy_eq_fixedCopy (m : Finset I) (w : I → S → ℝ) (g : (I → S) → ℂ) :
    (exteriorEnergy m w g : ℂ) =
      ∑ x : I → S, ∑ y : I → S,
        ((fullWeight w x * fixedCopyKernel m w x y : ℝ) : ℂ) * (g x * star (g y)) := by
  let X := ↥m → S
  let Z := {i : I // i ∉ m} → S
  let e := maskWords (S := S) m
  let wx := maskWeight m w
  let wz := outsideWeight m w
  let G := splitFn m g
  let F (x y : I → S) : ℂ :=
    ((fullWeight w x * fixedCopyKernel m w x y : ℝ) : ℂ) * (g x * star (g y))
  have hf (a b : X × Z) :
      F (e.symm a) (e.symm b) =
        if a.2 = b.2 then ((wx a.1 * wz a.2 * wx b.1 : ℝ) : ℂ) *
          (G a.1 a.2 * star (G b.1 b.2)) else 0 := by
    have hW := maskWords_product_weight m w (e.symm a)
    change wx (e (e.symm a)).1 * wz (e (e.symm a)).2 = fullWeight w (e.symm a) at hW
    rw [Equiv.apply_symm_apply] at hW
    unfold F
    rw [← hW, fixedCopyKernel_split, show maskWords m (e.symm a) = a from e.apply_symm_apply a,
      show maskWords m (e.symm b) = b from e.apply_symm_apply b]
    rcases a with ⟨a,z⟩
    rcases b with ⟨b,z'⟩
    change _ = if z = z' then _ else _
    by_cases h : z = z'
    · subst z'
      simp [G,splitFn,e,wx]
    · simp [h]
  change _ = ∑ x, ∑ y, F x y
  trans (∑ a : X × Z, ∑ b : X × Z, F (e.symm a) (e.symm b))
  · simp only [hf]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    have hs (x y : X) (z : Z) :
        (∑ z' : Z, if z = z' then ((wx x * wz z * wx y : ℝ) : ℂ) *
          (G x z * star (G y z')) else 0) =
        ((wx x * wz z * wx y : ℝ) : ℂ) * (G x z * star (G y z)) := by
      rw [Finset.sum_eq_single z]
      · simp
      · intro z' _ hz'
        simp [Ne.symm hz']
      · simp
    simp_rw [hs]
    rw [Finset.sum_comm]
    unfold exteriorEnergy exteriorMean
    simp only [Complex.ofReal_sum,Complex.ofReal_mul]
    apply Finset.sum_congr rfl
    intro z _
    let H (x : X) : ℂ := (wx x : ℂ) * G x z
    have hself : ((‖∑ x, H x‖^2 : ℝ) : ℂ) = (∑ x, H x) * star (∑ x, H x) := by
      rw [Complex.sq_norm]
      exact (Complex.mul_conj (∑ x, H x)).symm
    -- Express the squared absolute mean as a product of two independent means.
    change (wz z : ℂ) * ((‖∑ x, H x‖ ^ 2 : ℝ) : ℂ) = _
    rw [hself,star_sum,Finset.sum_mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    simp only [H, star_mul, Complex.star_def, Complex.conj_ofReal]
    ring
  · symm
    refine Fintype.sum_equiv e _ _ ?_
    intro x
    refine Fintype.sum_equiv e _ _ ?_
    intro y
    simp


omit [Fintype S] in
@[expose] def boolMask (b : I → Bool) : Finset I := Finset.univ.filter fun i => b i = true

@[expose] noncomputable def mixedCopyKernel (κ : ℝ) (w : I → S → ℝ) (x y : I → S) : ℝ :=
  ∏ i, ((if x i = y i then (1-κ) else 0) + κ * w i (y i))

omit [Fintype S] in
theorem average_fixedCopyKernel (κ : ℝ) (w : I → S → ℝ) (x y : I → S) :
    (∑ b : I → Bool, bernoulliWeight (fun _ => κ) b * fixedCopyKernel (boolMask b) w x y) =
      mixedCopyKernel κ w x y := by
  let H (i : I) (b : Bool) := bernoulliAtom κ b *
    (if b = true then w i (y i) else if x i = y i then 1 else 0)
  have h (b : I → Bool) :
      bernoulliWeight (fun _ => κ) b * fixedCopyKernel (boolMask b) w x y =
      ∏ i, H i (b i) := by
    rw [bernoulliWeight,fixedCopyKernel,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    simp [H,boolMask]
  simp_rw [h]
  rw [← Fintype.prod_sum H]
  unfold mixedCopyKernel
  apply Finset.prod_congr rfl
  intro i _
  by_cases hh : x i = y i <;> simp [H,bernoulliAtom,hh,mul_comm,add_comm]

@[expose] noncomputable def averagedExteriorEnergy (κ : ℝ) (w : I → S → ℝ)
    (g : (I → S) → ℂ) : ℝ :=
  ∑ b : I → Bool, bernoulliWeight (fun _ => κ) b * exteriorEnergy (boolMask b) w g

/-- If the free coordinate density is κ, the ordinary resampling noise
kernel retains the first letter with probability 1−κ. -/
theorem averagedExteriorEnergy_eq_noise (κ : ℝ) (w : I → S → ℝ) (g : (I → S) → ℂ) :
    (averagedExteriorEnergy κ w g : ℂ) =
      ∑ x : I → S, ∑ y : I → S,
        ((fullWeight w x * mixedCopyKernel κ w x y : ℝ) : ℂ) * (g x * star (g y)) := by
  unfold averagedExteriorEnergy
  simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  simp_rw [exteriorEnergy_eq_fixedCopy, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  simp only [Complex.ofReal_mul]
  have he (b : I → Bool) :
      (bernoulliWeight (fun _ => κ) b : ℂ) *
        ((fullWeight w x : ℂ) * (fixedCopyKernel (boolMask b) w x y : ℂ) *
          (g x * star (g y))) =
      ((bernoulliWeight (fun _ => κ) b * fixedCopyKernel (boolMask b) w x y : ℝ) : ℂ) *
        ((fullWeight w x : ℂ) * (g x * star (g y))) := by
    push_cast
    ring
  simp_rw [he]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, average_fixedCopyKernel]
  ring

@[expose] noncomputable def ternaryComplexNoiseStability {n : ℕ}
    (r : ℝ) (g : (Fin n → Fin 3) → ℂ) : ℂ :=
  ∑ x, ∑ y,
    ((tensorWordMass ternaryNoiseWeight x * tensorWordNoise (ternaryNoiseKernel r) x y : ℝ) : ℂ) *
      (g x * star (g y))

theorem averagedExteriorEnergy_ternary {n : ℕ} (κ : ℝ) (g : (Fin n → Fin 3) → ℂ) :
    (averagedExteriorEnergy κ (fun (_ : Fin n) => ternaryNoiseWeight) g : ℂ) =
      ternaryComplexNoiseStability (1-κ) g := by
  rw [averagedExteriorEnergy_eq_noise]
  unfold ternaryComplexNoiseStability
  have e (x y : Fin n → Fin 3) :
      mixedCopyKernel κ (fun (_ : Fin n) => ternaryNoiseWeight) x y =
      tensorWordNoise (ternaryNoiseKernel (1-κ)) x y := by
    unfold mixedCopyKernel tensorWordNoise
    apply Finset.prod_congr rfl
    intro i _
    rw [ternaryNoiseKernel]
    ring
  simp only [fullWeight,tensorWordMass,e]


@[expose] noncomputable def fixedPhaseOverlapMass (κ : ℝ) (w : I → S → ℝ)
    (f : (I → S) → ℂ) (G : I → S → ℂ) (η : ℝ) : ℝ :=
  ∑ b : I → Bool, bernoulliWeight (fun _ => κ) b *
    ∑ z : {i : I // i ∉ boolMask b} → S,
      if η ≤ phaseSliceScore (fun i => i ∈ boolMask b) w f G z
        then outsideWeight (boolMask b) w z else 0

theorem exteriorEnergy_ge_fixedPhaseOverlapMass (κ η : ℝ) (w : I → S → ℝ)
    (f : (I → S) → ℂ) (G : I → S → ℂ)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hη : 0 ≤ η)
    (hw : ∀ i v, 0 ≤ w i v) (hG : ∀ i v, ‖G i v‖ = 1) :
    η^2 * fixedPhaseOverlapMass κ w f G η ≤ averagedExteriorEnergy κ w (modulate f G) := by
  unfold fixedPhaseOverlapMass averagedExteriorEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  rw [exteriorEnergy_modulate _ _ _ _ hG, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (bernoulliWeight_nonneg _ (fun _ => hκ) (fun _ => hκ1) _)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z _
  have hz : 0 ≤ outsideWeight (boolMask b) w z := Finset.prod_nonneg fun i _ => hw i.val _
  by_cases h : η ≤ phaseSliceScore (fun i => i ∈ boolMask b) w f G z
  · rw [ite_eq_left h, mul_comm (η^2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη h 2) hz
  · rw [ite_eq_right h, mul_zero]
    exact mul_nonneg hz (sq_nonneg _)

omit [DecidableEq I] [Fintype S] in
theorem norm_modulate (f : (I → S) → ℂ) (G : I → S → ℂ)
    (hG : ∀ i v, ‖G i v‖ = 1) (x : I → S) : ‖modulate f G x‖ = ‖f x‖ := by
  simp [modulate,wordProductTest,norm_prod,hG]

/-- The mass bound furnished by thinning is a lower bound on standard
ternary noise stability of the fixed-phase modulation. -/
theorem ternary_stability_ge_fixedPhase_overlap {n : ℕ}
    (κ η δ : ℝ) (f : (Fin n → Fin 3) → ℂ) (G : Fin n → Fin 3 → ℂ)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hη : 0 ≤ η) (hG : ∀ i v, ‖G i v‖ = 1)
    (hd : δ ≤ fixedPhaseOverlapMass κ (fun (_ : Fin n) => ternaryNoiseWeight) f G η) :
    η^2*δ ≤ (ternaryComplexNoiseStability (1-κ) (modulate f G)).re := by
  have H := exteriorEnergy_ge_fixedPhaseOverlapMass κ η
    (fun (_ : Fin n) => ternaryNoiseWeight) f G hκ hκ1 hη
    (fun _ _ => by norm_num [ternaryNoiseWeight]) hG
  have he := congrArg Complex.re (averagedExteriorEnergy_ternary κ (modulate f G))
  rw [Complex.ofReal_re] at he
  exact ((mul_le_mul_of_nonneg_left hd (sq_nonneg _)).trans H).trans_eq he

#print axioms ternary_stability_ge_fixedPhase_overlap
#print axioms averagedExteriorEnergy_ternary
#print axioms exteriorMean_modulate_norm
#print axioms exteriorEnergy_eq_fixedCopy
end PhaseModulatedStability
end Green17

