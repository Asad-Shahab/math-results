module
public import Green17.ProductVoteMoments
public import Green17.BernoulliDegree
public import Mathlib.Analysis.Real.Sqrt

/-! A high-phase-energy block of low aggregate influence. -/
public section
open scoped BigOperators
namespace Green17
namespace InfluenceDeletion

open VotingBessel ProductVoteMoments
open Classical
variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable abbrev BMass (p : ℝ) : (I → Bool) → ℝ := wordMass (fun _ => bernoulliAtom p)
noncomputable abbrev bitAt (i : I) : (I → Bool) → ℝ := bit (fun i x => x i) i

theorem bMass_total (p : ℝ) : ∑ x : I → Bool, BMass p x = 1 :=
  wordMass_total _ (fun _ => by simp [bernoulliAtom])

omit [DecidableEq I] in
theorem bMass_nonneg (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (x : I → Bool) :
    0 ≤ BMass p x := wordMass_nonneg _ (fun i b => by cases b <;>
      simp [bernoulliAtom,hp,sub_nonneg.mpr hp1]) x

theorem bitAt_avg (p : ℝ) (i : I) : avg (BMass p) (bitAt i) = p := by
  trans ∑ b : Bool, bernoulliAtom p b * (if b then (1 : ℝ) else 0)
  · exact avg_coord (fun _ => bernoulliAtom p) (fun b => if b then 1 else 0) i (fun _ => by simp [bernoulliAtom])
  · simp [bernoulliAtom]

theorem bitAt_mul_avg (p : ℝ) (i j : I) :
    avg (BMass p) (fun x => bitAt i x * bitAt j x) = if i = j then p else p^2 := by
  by_cases h : i = j
  · subst j
    rw [ite_eq_left_iff.mpr (by simp)]
    have hb (x : I → Bool) : bitAt i x * bitAt i x = bitAt i x := by
      cases hx : x i <;> simp [bitAt,bit,hx]
    simpa only [hb] using bitAt_avg p i
  · rw [ite_eq_right h,pow_two]
    have H : (∑ b : Bool, bernoulliAtom p b * (if b then (1 : ℝ) else 0)) = p := by
      simp [bernoulliAtom]
    calc
      _ = (∑ b : Bool, bernoulliAtom p b * (if b then (1 : ℝ) else 0)) *
          (∑ b : Bool, bernoulliAtom p b * (if b then (1 : ℝ) else 0)) :=
        avg_two_coords (fun _ => bernoulliAtom p) (fun b => if b then 1 else 0)
          (fun b => if b then 1 else 0) i j h (fun _ => by simp [bernoulliAtom])
      _ = _ := by rw [H]

theorem selectedSum_mean (p : ℝ) (a : I → ℝ) :
    avg (BMass p) (fun x => ∑ i, a i * bitAt i x) = p * ∑ i, a i := by
  rw [avg_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [avg_const_mul,bitAt_avg,mul_comm]

theorem centeredSelection_covariance (p : ℝ) (i j : I) :
    avg (BMass p) (fun x => (bitAt i x-p)*(bitAt j x-p)) =
      if i = j then p*(1-p) else 0 := by
  rw [avg_centered_mul _ _ _ (bMass_total p), bitAt_avg,bitAt_avg,bitAt_mul_avg]
  by_cases h : i = j <;> simp [h] <;> ring

theorem selectedSum_variance (p : ℝ) (a : I → ℝ) :
    avg (BMass p) (fun x => ((∑ i, a i * bitAt i x) - p * ∑ i, a i)^2) =
      p*(1-p)*(∑ i, (a i)^2) := by
  have hc (x : I → Bool) :
      (∑ i, a i * bitAt i x) - p * ∑ i, a i = ∑ i, a i * (bitAt i x-p) := by
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [hc,pow_two,Finset.sum_mul_sum,avg_sum]
  trans ∑ i, ∑ j, (a i*a j) * (if i = j then p*(1-p) else 0)
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [← centeredSelection_covariance p i j,← avg_const_mul]
    exact avg_congr _ (fun x => by ring)
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp
      ring
    · intro j _ hij
      simp [Ne.symm hij]
    · simp

theorem exists_le_avg {Ω : Type*} [Fintype Ω] [Nonempty Ω] (w f : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1) : ∃ x, f x ≤ avg w f := by
  obtain ⟨x,_,hx⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  exact ⟨x, (avg_const w h1 (f x)).symm.le.trans
    (avg_mono w _ _ hw (fun y => hx y (Finset.mem_univ _)))⟩

omit [DecidableEq I] in
/-- Bernoulli deletion of rate (1/\sqrt S) yields substantial retained energy
and small total influence, with no dependence on the ambient dimension. -/
theorem exists_low_influence_high_energy_subset (h v : I → ℝ)
    (hh : ∀ i, 0 ≤ h i) (hh1 : ∀ i, h i ≤ 1) (hv : ∀ i, 0 ≤ v i)
    (HS : 256 ≤ ∑ i, h i) (M : ℝ) (HM : (∑ i, v i) ≤ M) :
    ∃ J : Finset I, Real.sqrt (∑ i, h i)/2 ≤ ∑ i ∈ J, h i ∧
      (∑ i ∈ J, v i) ≤ 2*M / Real.sqrt (∑ i, h i) := by
  let S := ∑ i, h i
  let t := Real.sqrt S
  have hS : 0 ≤ S := by dsimp [S]; linarith
  have ht₂ : t^2 = S := Real.sq_sqrt hS
  have ht : 16 ≤ t := by
    calc
      16 = Real.sqrt 256 := by rw [show (256 : ℝ) = 16^2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ t := Real.sqrt_le_sqrt HS
  have ht₀ : 0 < t := by linarith
  have hm : 0 ≤ M := (Finset.sum_nonneg fun i _ => hv i).trans HM
  change ∃ J : Finset I, t/2 ≤ ∑ i ∈ J, h i ∧ (∑ i ∈ J, v i) ≤ 2*M/t
  rcases hm.eq_or_lt with hm0 | hm0
  · refine ⟨Finset.univ,?_,?_⟩
    · change t/2 ≤ S
      nlinarith [mul_nonneg ht₀.le (show 0 ≤ t-16 by linarith)]
    · simpa [← hm0] using HM
  let p := 1/t
  have hp : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := (div_le_one ht₀).mpr (by linarith)
  have hpt : p*S = t := by
    rw [← ht₂]
    dsimp [p]
    field_simp
  let H (x : I → Bool) : ℝ := ∑ i, h i * bitAt i x
  let V (x : I → Bool) : ℝ := ∑ i, v i * bitAt i x
  let C := t^3/16
  have hc : 0 ≤ C := by positivity
  let F (x : I → Bool) := M*(H x-t)^2+C*V x
  have hvar : avg (BMass p) (fun x => (H x-t)^2) ≤ t := by
    change avg (BMass p) (fun x => ((∑ i, h i * bitAt i x)-t)^2) ≤ t
    conv_lhs => rw [← hpt, selectedSum_variance]
    have hs : (∑ i, (h i)^2) ≤ S := by
      apply Finset.sum_le_sum
      intro i _
      nlinarith [mul_nonneg (hh i) (sub_nonneg.mpr (hh1 i))]
    calc
      _ ≤ p*(1-p)*S := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = (1-p)*t := by rw [mul_comm p, mul_assoc, hpt]
      _ ≤ t := by nlinarith [mul_nonneg hp ht₀.le]
  have hcost : avg (BMass p) V ≤ p*M := by
    unfold V
    rw [selectedSum_mean]
    exact mul_le_mul_of_nonneg_left HM hp
  have hF : avg (BMass p) F ≤ M*t^2/8 := by
    unfold F
    rw [avg_add, avg_const_mul, avg_const_mul]
    calc
      _ ≤ M*t+C*(p*M) := add_le_add (mul_le_mul_of_nonneg_left hvar hm)
        (mul_le_mul_of_nonneg_left hcost hc)
      _ ≤ M*t^2/8 := by
        have H₁ : M*t ≤ M*t^2/16 := by
          rw [mul_div_assoc]
          apply mul_le_mul_of_nonneg_left _ hm
          nlinarith [mul_nonneg ht₀.le (show 0 ≤ t-16 by linarith)]
        have H₂ : C*(p*M) = M*t^2/16 := by
          dsimp [C,p]
          field_simp
        linarith
  obtain ⟨x,hx⟩ := exists_le_avg (BMass p) F (bMass_nonneg p hp hp1) (bMass_total p)
  have hxF := hx.trans hF
  have hxV : 0 ≤ V x := by
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (hv i) (by dsimp [bitAt,bit]; split <;> norm_num)
  have hxH : t/2 ≤ H x := by
    have h1 : M*(H x-t)^2 ≤ M*(t^2/8) := by
      have hcV := mul_nonneg hc hxV
      change M*(H x-t)^2+C*V x ≤ _ at hxF
      linarith
    have h2 := (mul_le_mul_iff_right₀ hm0).mp h1
    by_contra! hbad
    have Hsq := pow_le_pow_left₀ (show 0 ≤ t/2 by positivity)
      (show t/2 ≤ t-H x by linarith) 2
    have hpos := sq_pos_of_pos ht₀
    nlinarith
  have hxCost : V x ≤ 2*M/t := by
    have hb : C*V x ≤ M*t^2/8 := by
      exact (le_add_of_nonneg_left (mul_nonneg hm (sq_nonneg (H x-t)))).trans hxF
    apply (le_div_iff₀ ht₀).mpr
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos ht₀)).mp
    dsimp [C] at hb
    linarith only [hb]
  refine ⟨Finset.univ.filter (fun i => x i = true),?_,?_⟩
  · convert hxH using 1
    unfold H
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by cases hx : x i <;> simp [bitAt,bit,hx]
  · convert hxCost using 1
    unfold V
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by cases hx : x i <;> simp [bitAt,bit,hx]

#print axioms exists_low_influence_high_energy_subset
end InfluenceDeletion
end Green17
