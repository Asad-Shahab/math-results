module
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Ring

/-! Canonical unit phases and the product correlation distance bound. -/
public section
open scoped BigOperators
namespace Green17

@[expose] def canonicalPhase {S : Type*} (σ : S) (P : S → ℂ) (a : S) : ℂ := P a * star (P σ)

theorem canonicalPhase_norm {S : Type*} (σ : S) (P : S → ℂ) (hP : ∀ a, ‖P a‖ = 1) (a : S) :
    ‖canonicalPhase σ P a‖ = 1 := by simp [canonicalPhase,hP]

theorem canonicalPhase_reference {S : Type*} (σ : S) (P : S → ℂ) (hP : ‖P σ‖ = 1) :
    canonicalPhase σ P σ = 1 := by
  rw [canonicalPhase,Complex.star_def,Complex.mul_conj,← Complex.sq_norm,hP]
  norm_num

theorem canonicalPhase_rotation {S : Type*} (σ : S) (P : S → ℂ) (c : ℂ) (hc : ‖c‖ = 1) :
    canonicalPhase σ (fun a => c*P a) = canonicalPhase σ P := by
  funext a
  have hcc : c * star c = 1 := by
    rw [Complex.star_def,Complex.mul_conj,← Complex.sq_norm,hc]
    norm_num
  unfold canonicalPhase
  rw [star_mul]
  calc
    _ = (c * star c) * (P a * star (P σ)) := by ring
    _ = _ := by rw [hcc,one_mul]

private theorem unitPhase_weighted_variance {S : Type*} [Fintype S]
    (p : S → ℝ) (z : S → ℂ) (hp1 : ∑ a, p a = 1) (hz : ∀ a, ‖z a‖ = 1) :
    (∑ a, ∑ b, p a * p b * ‖z a-z b‖^2) =
      2*(1-‖∑ a, (p a:ℂ)*z a‖^2) := by
  let U := ∑ a, (p a:ℂ)*z a
  have hpoint (a b : S) : ‖z a-z b‖^2 = 2-2*(z a*star (z b)).re := by
    rw [Complex.sq_norm, Complex.normSq_sub, ← Complex.sq_norm, ← Complex.sq_norm,
      hz a,hz b]
    norm_num
  have hs : (∑ a, ∑ b, p a*p b*(z a*star (z b)).re) = ‖U‖^2 := by
    rw [Complex.sq_norm]
    have he : U * star U = (Complex.normSq U : ℂ) := Complex.mul_conj U
    have hRe := congrArg Complex.re he
    change (U * star U).re = _ at hRe
    rw [Complex.ofReal_re] at hRe
    rw [← hRe]
    unfold U
    rw [star_sum,Finset.sum_mul_sum,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro b _
    have hstar : star (p b : ℂ) = (p b : ℂ) := Complex.conj_ofReal _
    rw [star_mul,hstar,show (p a : ℂ)*z a*(star (z b)*(p b:ℂ)) =
      ((p a*p b:ℝ):ℂ)*(z a*star (z b)) by push_cast; ring, Complex.re_ofReal_mul]
  calc
    _ = ∑ a, ∑ b, (2*(p a*p b)-2*(p a*p b*(z a*star (z b)).re)) := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [hpoint]
      ring
    _ = _ := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hs, hp1, mul_one]
      dsimp [U]; ring

/-- Anchoring a coordinate at the reference removes the rotational ambiguity.
Its squared weighted distance is paid for by the single-coordinate overlap deficit. -/
theorem canonicalPhase_deficit {S : Type*} [Fintype S]
    (p : S → ℝ) (σ : S) (P Q : S → ℂ) (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    (hP : ∀ a, ‖P a‖ = 1) (hQ : ∀ a, ‖Q a‖ = 1) :
    p σ / 4 * (∑ a, p a * ‖canonicalPhase σ P a-canonicalPhase σ Q a‖^2) ≤
      1-‖(∑ a, (p a : ℂ) * (P a * star (Q a)))‖ := by
  classical
  let P' := canonicalPhase σ P
  let Q' := canonicalPhase σ Q
  let z (a : S) := P' a * star (Q' a)
  have hnP (a : S) : ‖P' a‖ = 1 := canonicalPhase_norm σ P hP a
  have hnQ (a : S) : ‖Q' a‖ = 1 := canonicalPhase_norm σ Q hQ a
  have hz (a : S) : ‖z a‖ = 1 := by simp [z,hnP,hnQ]
  have hzσ : z σ = 1 := by
    dsimp only [z,P',Q']
    rw [canonicalPhase_reference σ P (hP σ),canonicalPhase_reference σ Q (hQ σ)]
    simp
  let U := ‖∑ a, (p a:ℂ)*z a‖
  have hU : U ≤ 1 := by
    refine (norm_sum_le _ _).trans_eq ?_
    simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp _),hz,hp1]
  have hrow (a : S) : ‖z a-z σ‖ = ‖P' a-Q' a‖ := by
    have hq : Q' a * star (Q' a) = 1 := by
      rw [Complex.star_def,Complex.mul_conj,← Complex.sq_norm,hnQ]
      norm_num
    rw [hzσ,show z a - 1 = (P' a-Q' a)*star (Q' a) by dsimp only [z]; rw [sub_mul,hq]]
    simp [hnQ]
  have hh : p σ * (∑ a, p a*‖P' a-Q' a‖^2) ≤ 2*(1-U^2) := by
    rw [← unitPhase_weighted_variance p z hp1 hz,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    rw [← hrow,← mul_assoc,mul_comm (p σ)]
    exact Finset.single_le_sum (f := fun b => p a*p b*‖z a-z b‖^2)
      (fun b _ => mul_nonneg (mul_nonneg (hp a) (hp b)) (sq_nonneg _)) (Finset.mem_univ σ)
  have hu_eq : U = ‖(∑ a, (p a : ℂ) * (P a * star (Q a)))‖ := by
    let c := star (P σ) * Q σ
    have hc : ‖c‖ = 1 := by simp [c,hP,hQ]
    have hc' : (∑ a, (p a:ℂ)*z a) = c * (∑ a, (p a : ℂ) * (P a * star (Q a))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      simp only [c,z,P',Q',canonicalPhase,star_mul,star_star]
      ring
    simp only [U,hc',norm_mul,hc,one_mul]
  rw [← hu_eq]
  change p σ / 4 * (∑ a, p a * ‖P' a-Q' a‖^2) ≤ 1-U
  nlinarith [sq_nonneg (U-1)]


/-- The squared Euclidean distance of canonical coordinates. -/
@[expose] noncomputable def canonicalPhaseDistanceSq {I S : Type*} [Fintype I] [Fintype S]
    (σ : S) (P Q : I → S → ℂ) : ℝ :=
  ∑ i, ∑ a, ‖canonicalPhase σ (P i) a-canonicalPhase σ (Q i) a‖^2

/-- The product overlap factors into coordinate overlaps exactly. -/
theorem phaseProductOverlap_factor {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (p : I → S → ℝ) (P Q : I → S → ℂ) :
    ‖∑ x : I → S, ((∏ i, p i (x i) : ℝ):ℂ) *
      ((∏ i, P i (x i)) * star (∏ i, Q i (x i)))‖ =
      ∏ i, ‖∑ a, (p i a:ℂ)*(P i a*star (Q i a))‖ := by
  rw [← norm_prod, Fintype.prod_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [Complex.ofReal_prod,star_prod,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]

/-- BKLM VI Lemma 7.2 for unit phases, with a concrete atom-mass constant. -/
theorem phaseProductOverlap_le_exp_canonicalDistanceSq {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S]
    (δ : ℝ) (σ : S) (p : I → S → ℝ) (P Q : I → S → ℂ)
    (hδ : 0 ≤ δ) (hp : ∀ i a, δ ≤ p i a) (hp1 : ∀ i, ∑ a, p i a = 1)
    (hP : ∀ i a, ‖P i a‖ = 1) (hQ : ∀ i a, ‖Q i a‖ = 1) :
    ‖∑ x : I → S, ((∏ i, p i (x i) : ℝ):ℂ) *
      ((∏ i, P i (x i)) * star (∏ i, Q i (x i)))‖ ≤
      Real.exp (-(δ^2/4)*canonicalPhaseDistanceSq σ P Q) := by
  rw [phaseProductOverlap_factor]
  let D (i : I) := ∑ a, ‖canonicalPhase σ (P i) a-canonicalPhase σ (Q i) a‖^2
  have hh (i : I) :
      ‖∑ a, (p i a : ℂ)*(P i a*star (Q i a))‖ ≤ Real.exp (-(δ^2/4)*D i) := by
    have h := canonicalPhase_deficit (p i) σ (P i) (Q i) (fun a => hδ.trans (hp i a))
      (hp1 i) (hP i) (hQ i)
    have hs : δ * D i ≤ ∑ a, p i a * ‖canonicalPhase σ (P i) a-canonicalPhase σ (Q i) a‖^2 := by
      unfold D
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hp i a) (sq_nonneg _)
    have hD : 0 ≤ D i := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hL := mul_le_mul (div_le_div_of_nonneg_right (hp i σ) (by norm_num : (0:ℝ) ≤ 4))
      hs (mul_nonneg hδ hD) (by linarith [hp i σ])
    have Hd : (δ^2/4)*D i ≤ 1 - ‖∑ a, (p i a : ℂ)*(P i a*star (Q i a))‖ :=
      (show (δ^2/4)*D i = (δ/4)*(δ*D i) by ring).le.trans (hL.trans h)
    refine (show ‖∑ a, (p i a : ℂ)*(P i a*star (Q i a))‖ ≤ 1-(δ^2/4)*D i
      by linarith).trans ?_
    calc
      _ = -(δ^2/4*D i)+1 := by ring
      _ ≤ Real.exp (-(δ^2/4*D i)) := Real.add_one_le_exp _
      _ = _ := by congr 1; ring
  calc
    _ ≤ ∏ i, Real.exp (-(δ^2/4)*D i) :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hh i)
    _ = _ := by
      rw [← Real.exp_sum, ← Finset.mul_sum]
      rfl


private theorem unitNorm_distance_formula {S : Type*} [Fintype S]
    (p : S → ℝ) (P Q : S → ℂ) (hp1 : ∑ a, p a = 1)
    (hP : ∀ a, ‖P a‖ = 1) (hQ : ∀ a, ‖Q a‖ = 1) :
    (∑ a, p a * ‖P a-Q a‖^2) = 2*(1-(∑ a, (p a:ℂ)*(P a*star (Q a))).re) := by
  have h (a : S) : ‖P a-Q a‖^2 = 2-2*(P a*star (Q a)).re := by
    rw [Complex.sq_norm,Complex.normSq_sub,← Complex.sq_norm,← Complex.sq_norm,hP,hQ]
    norm_num
  calc
    _ = 2*(∑ a, p a) - 2*(∑ a, p a*(P a*star (Q a)).re) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib,h]
      exact Finset.sum_congr rfl fun a _ => by ring
    _ = _ := by
      rw [hp1,Complex.re_sum]
      simp only [Complex.re_ofReal_mul]
      ring

private theorem product_one_sub_le_sum {I : Type*} [Fintype I]
    (r : I → ℝ) (hr : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1) :
    1-(∏ i, r i) ≤ ∑ i, (1-r i) := by
  classical
  have h (s : Finset I) : 1-(∏ i ∈ s, r i) ≤ ∑ i ∈ s, (1-r i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi]
      have hnon : 0 ≤ 1-(∏ j ∈ s, r j) := sub_nonneg.mpr
        (Finset.prod_le_one₀ (fun j _ => hr j) (fun j _ => hr1 j))
      have hmul := mul_le_of_le_one_left hnon (hr1 i)
      linarith
  exact h Finset.univ

private theorem phase_modulus_align (z : ℂ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ (c*z).re = ‖z‖ := by
  by_cases h : z = 0
  · exact ⟨1,by simp,by simp [h]⟩
  have hn : ‖z‖ ≠ 0 := by simpa using h
  refine ⟨star z / (‖z‖:ℂ),?_,?_⟩
  · rw [norm_div,norm_star,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),div_self hn]
  · have he : (star z / (‖z‖:ℂ))*z = (‖z‖:ℂ) := by
      rw [div_mul_eq_mul_div]
      apply (div_eq_iff (by exact_mod_cast hn)).2
      rw [← Complex.ofReal_mul, ← pow_two, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
      rfl
    rw [he,Complex.ofReal_re]

/-- BKLM VI Lemma 7.3: if two anchored families are close coordinatewise,
the weighted L² distance of the products after one global phase correction
is at most the squared (unweighted) canonical-coordinate distance. -/
theorem canonicalPhase_product_distance_le {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S]
    (σ : S) (p : I → S → ℝ) (P Q : I → S → ℂ)
    (hp : ∀ i a, 0 ≤ p i a) (hp1 : ∀ i, ∑ a, p i a = 1)
    (hP : ∀ i a, ‖P i a‖ = 1) (hQ : ∀ i a, ‖Q i a‖ = 1) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      (∑ x : I → S, (∏ i, p i (x i)) *
        ‖c*(∏ i, canonicalPhase σ (P i) (x i)) - ∏ i, canonicalPhase σ (Q i) (x i)‖^2) ≤
        canonicalPhaseDistanceSq σ P Q := by
  let P' (i : I) := canonicalPhase σ (P i)
  let Q' (i : I) := canonicalPhase σ (Q i)
  let W (x : I → S) := ∏ i, p i (x i)
  let F (x : I → S) := ∏ i, P' i (x i)
  let G (x : I → S) := ∏ i, Q' i (x i)
  let z := ∑ x, (W x:ℂ)*(F x*star (G x))
  let z' (i : I) := ∑ a, (p i a:ℂ)*(P' i a*star (Q' i a))
  have hP' (i : I) (a : S) : ‖P' i a‖ = 1 := canonicalPhase_norm σ (P i) (hP i) a
  have hQ' (i : I) (a : S) : ‖Q' i a‖ = 1 := canonicalPhase_norm σ (Q i) (hQ i) a
  have hW : ∑ x, W x = 1 := by
    unfold W
    rw [← Fintype.prod_sum]
    simp [hp1]
  obtain ⟨c,hc,hcz⟩ := phase_modulus_align z
  refine ⟨c,hc,?_⟩
  change (∑ x, W x * ‖c*F x-G x‖^2) ≤ _
  have hform := unitNorm_distance_formula W (fun x => c*F x) G hW
    (fun x => by simp [F,hc,hP']) (fun x => by simp [G,hQ'])
  rw [hform]
  have hcz' : (∑ a, (W a:ℂ)*(c*F a*star (G a))) = c*z := by
    unfold z
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hcz',hcz]
  have hfact : ‖z‖ = ∏ i, ‖z' i‖ := phaseProductOverlap_factor p P' Q'
  rw [hfact]
  have hn (i : I) : ‖z' i‖ ≤ 1 := by
    unfold z'
    refine (norm_sum_le _ _).trans_eq ?_
    simp [hP',hQ',Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp i _),hp1]
  have hrow (i : I) : 2*(1-‖z' i‖) ≤ ∑ a, ‖P' i a-Q' i a‖^2 := by
    calc
      _ ≤ 2*(1-(z' i).re) := by linarith [Complex.re_le_norm (z' i)]
      _ = ∑ a, p i a*‖P' i a-Q' i a‖^2 :=
        (unitNorm_distance_formula (p i) (P' i) (Q' i) (hp1 i) (hP' i) (hQ' i)).symm
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro a _
        have hpa : p i a ≤ 1 := by
          rw [← hp1 i]
          exact Finset.single_le_sum (fun a _ => hp i a) (Finset.mem_univ a)
        exact mul_le_of_le_one_left (sq_nonneg _) hpa
  have hb := product_one_sub_le_sum (fun i => ‖z' i‖) (fun _ => norm_nonneg _) hn
  refine (mul_le_mul_of_nonneg_left hb (by norm_num)).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => hrow i

end Green17
