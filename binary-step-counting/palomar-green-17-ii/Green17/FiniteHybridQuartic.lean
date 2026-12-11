module
public import Green17.GaussianQuarticQuadrature
public import Green17.HeterogeneousDegreeQuartic
public import Green17.TernaryNoiseModes

public section
open scoped BigOperators
namespace Green17

abbrev HybridAtom := Fin 3 × Fin 3

@[expose] noncomputable def hybridAtomMass (b : Bool) (x : HybridAtom) : ℝ :=
  if b then quarticGaussWeight x.1 * quarticGaussWeight x.2 else
    ternaryNoiseWeight x.1 * ternaryNoiseWeight x.2

@[expose] noncomputable def hybridModeLeft (b : Bool) (k x : Fin 3) : ℝ :=
  if b then (if k = 1 then quarticGaussAtom x else 1) else ternaryNoiseScore k x

@[expose] noncomputable def hybridModeRight (b : Bool) (k x : Fin 3) : ℝ :=
  if b && decide (k = 2) then quarticGaussAtom x else 1

@[expose] noncomputable def hybridMode (b : Bool) (k : Fin 3) (x : HybridAtom) : ℝ :=
  hybridModeLeft b k x.1 * hybridModeRight b k x.2

theorem hybridAtomMass_lb (b : Bool) (x : HybridAtom) : 1/36 ≤ hybridAtomMass b x := by
  cases b
  · norm_num [hybridAtomMass, ternaryNoiseWeight]
  · change 1/36 ≤ quarticGaussWeight x.1 * quarticGaussWeight x.2
    calc
      _ = (1/6:ℝ) * (1/6) := by norm_num
      _ ≤ _ := mul_le_mul (quarticGaussWeight_lb x.1) (quarticGaussWeight_lb x.2)
        (by norm_num) ((by norm_num : (0:ℝ) ≤ 1/6).trans (quarticGaussWeight_lb x.1))

private theorem pairWeight_sum (u v : Fin 3 → ℝ) :
    (∑ x : HybridAtom, u x.1 * v x.2) = (∑ a, u a) * ∑ b, v b := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  simp only [Finset.mul_sum]

private theorem ternaryWeight_sum : ∑ a : Fin 3, ternaryNoiseWeight a = 1 := by
  norm_num [Fin.sum_univ_three, ternaryNoiseWeight]

theorem hybridAtomMass_sum (b : Bool) : ∑ x, hybridAtomMass b x = 1 := by
  cases b
  · change (∑ x : HybridAtom, ternaryNoiseWeight x.1 * ternaryNoiseWeight x.2) = _
    rw [pairWeight_sum, ternaryWeight_sum, one_mul]
  · change (∑ x : HybridAtom, quarticGaussWeight x.1 * quarticGaussWeight x.2) = _
    rw [pairWeight_sum, quarticGaussWeight_sum, one_mul]

theorem hybridMode_zero (b : Bool) (x : HybridAtom) : hybridMode b 0 x = 1 := by
  cases b <;> norm_num [hybridMode, hybridModeLeft, hybridModeRight, ternaryNoiseScore]

private theorem pairWeight_modeProduct (u f g a b : Fin 3 → ℝ) :
    (∑ x : HybridAtom, (u x.1 * u x.2) * ((f x.1 * a x.2) * (g x.1 * b x.2))) =
      (∑ x, u x * (f x * g x)) * (∑ x, u x * (a x * b x)) := by
  rw [← pairWeight_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem hybridMode_orthogonal (b : Bool) (k l : Fin 3) :
    (∑ x, hybridAtomMass b x * (hybridMode b k x * hybridMode b l x)) =
      if k=l then 1 else 0 := by
  cases b
  · change (∑ x : HybridAtom, (ternaryNoiseWeight x.1 * ternaryNoiseWeight x.2) *
        ((ternaryNoiseScore k x.1 * 1) * (ternaryNoiseScore l x.1 * 1))) = _
    rw [pairWeight_modeProduct ternaryNoiseWeight (ternaryNoiseScore k) (ternaryNoiseScore l)
      (fun _ => 1) (fun _ => 1), ternaryNoiseScore_orthogonal]
    simp [ternaryWeight_sum]
  · change (∑ x : HybridAtom, (quarticGaussWeight x.1 * quarticGaussWeight x.2) *
        ((hybridModeLeft true k x.1 * hybridModeRight true k x.2) *
          (hybridModeLeft true l x.1 * hybridModeRight true l x.2))) = _
    rw [pairWeight_modeProduct]
    have hs : (∑ x, quarticGaussWeight x * (quarticGaussAtom x * quarticGaussAtom x)) = 1 := by
      simpa only [← pow_two] using quarticGaussAtom_second
    fin_cases k <;> fin_cases l <;>
      norm_num [hybridModeLeft, hybridModeRight, quarticGaussWeight_sum, quarticGaussAtom_mean, hs]

/-- Uniform fourth moment for the positive finite hybrid law before performing
the exact moment transfer back to the Gaussian coordinates. -/
theorem finiteHybrid_quartic {n : ℕ} (b : Fin n → Bool)
    (d : ℕ) (c : (Fin n → Fin 3) → ℝ) (hc : ∀ k, d < varyingDegree k → c k = 0) :
    (∑ x, varyingWordMass (fun i => hybridAtomMass (b i)) x *
      (∑ k, c k * varyingWordMode (fun i => hybridMode (b i)) k x)^4) ≤
      ((36:ℝ)^(2*d) * ∑ k, (c k)^2)^2 := by
  have h := varyingDegreeResampleQuartic (fun i => hybridAtomMass (b i))
    (fun i => hybridMode (b i)) (m := 1/36) (θ := 1/36)
    (by norm_num) (by norm_num) (fun i => hybridAtomMass_lb (b i))
    (fun i => hybridAtomMass_sum (b i)) le_rfl (by norm_num)
    (fun i => hybridMode_zero (b i)) (fun i => hybridMode_orthogonal (b i)) d c hc
  norm_num at h
  exact h

#print axioms finiteHybrid_quartic
end Green17
