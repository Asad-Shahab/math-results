module
public import Green17.JointSiteReplacement
public import Green17.JointHybridInfluence

public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17

variable {n : ℕ}

@[expose] noncomputable def siteSliceCoefficient
    (b : Fin (n+1) → Bool) (j : Fin 3) (c : (Fin (n+1) → Fin 3) → ℝ)
    (i : Fin (n+1)) (k : Fin 3) (z : ∀ t : Fin n, JointHybridBlock (b (i.succAbove t))) : ℝ :=
  ∑ w : Fin n → Fin 3, c (Fin.insertNth i k w) *
    ∏ t, roleHybridSiteMode (b (i.succAbove t)) (w t) (jointHybridRole (b (i.succAbove t)) j (z t))

theorem roleHybridSiteMode_zero (b : Bool) (x : RoleHybridSite b) :
    roleHybridSiteMode b 0 x = 1 := by
  cases b
  · change ternaryNoiseScore 0 x = 1
    simp [ternaryNoiseScore]
  · change gaussianPairMode 0 x = 1
    norm_num [gaussianPairMode]

/-- The low-degree polynomial is exactly affine in the whole vector of
three-role scores at a chosen site, even if that site is not the first. -/
theorem jointHybridPolynomial_split_site
    (b : Fin (n+1) → Bool) (j : Fin 3) (c : (Fin (n+1) → Fin 3) → ℝ)
    (i : Fin (n+1)) (x : ∀ t, JointHybridBlock (b t)) :
    jointHybridPolynomial b j c x =
      siteSliceCoefficient b j c i 0 (fun t => x (i.succAbove t)) +
        ∑ k : Fin 2, siteSliceCoefficient b j c i k.succ (fun t => x (i.succAbove t)) *
          jointSiteScore (b i) (j,k) (x i) := by
  classical
  let g := fun w : Fin (n+1) → Fin 3 =>
    c w * ∏ t, roleHybridSiteMode (b t) (w t) (jointHybridRole (b t) j (x t))
  change (∑ w, g w) = _
  let e := Fin.insertNthEquiv (fun _ : Fin (n+1) => Fin 3) i
  rw [← (Fintype.sum_equiv e (fun w => g (e w)) g (fun _ => rfl)),
    Fintype.sum_prod_type]
  have hh (k : Fin 3) :
      (∑ w : Fin n → Fin 3, g (e (k,w))) =
      siteSliceCoefficient b j c i k (fun t => x (i.succAbove t)) *
        roleHybridSiteMode (b i) k (jointHybridRole (b i) j (x i)) := by
    unfold siteSliceCoefficient
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro w _
    change c (Fin.insertNth i k w) * (∏ t,
      roleHybridSiteMode (b t) (Fin.insertNth (α := fun _ => Fin 3) i k w t) (jointHybridRole (b t) j (x t))) = _
    rw [Fin.prod_univ_succAbove _ i]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    ring
  simp_rw [hh]
  rw [Fin.sum_univ_succ]
  rw [roleHybridSiteMode_zero, mul_one]
  rfl

/-- Joint test phase of all three row polynomials has a single six-score
linear term at the chosen input site. -/
theorem jointHybrid_sum_split_site
    (b : Fin (n+1) → Bool) (c : Fin 3 → (Fin (n+1) → Fin 3) → ℝ)
    (i : Fin (n+1)) (x : ∀ t, JointHybridBlock (b t)) :
    (∑ j, jointHybridPolynomial b j (c j) x) =
      (∑ j, siteSliceCoefficient b j (c j) i 0 (fun t => x (i.succAbove t))) +
        jointSiteLinear (b i)
          (fun e => siteSliceCoefficient b e.1 (c e.1) i e.2.succ (fun t => x (i.succAbove t)))
          (x i) := by
  calc
    _ = ∑ j, (siteSliceCoefficient b j (c j) i 0 (fun t => x (i.succAbove t)) +
        ∑ k : Fin 2, siteSliceCoefficient b j (c j) i k.succ (fun t => x (i.succAbove t)) *
          jointSiteScore (b i) (j,k) (x i)) :=
      Finset.sum_congr rfl (fun j _ => jointHybridPolynomial_split_site b j (c j) i x)
    _ = _ := by rw [Finset.sum_add_distrib, jointSiteLinear, Fintype.sum_prod_type]

theorem siteSliceCoefficient_active
    (b : Fin (n+1) → Bool) (j : Fin 3) (c : (Fin (n+1) → Fin 3) → ℝ)
    (i : Fin (n+1)) (k : Fin 3) (z : ∀ t : Fin n, JointHybridBlock (b (i.succAbove t))) :
    siteSliceCoefficient b j (activeModeCoeffs c i) i k z =
      if k = 0 then 0 else siteSliceCoefficient b j c i k z := by
  by_cases hk : k = 0 <;> simp [siteSliceCoefficient, activeModeCoeffs, hk]

theorem jointHybrid_active_sum_is_site_linear
    (b : Fin (n+1) → Bool) (c : Fin 3 → (Fin (n+1) → Fin 3) → ℝ)
    (i : Fin (n+1)) (x : ∀ t, JointHybridBlock (b t)) :
    (∑ j, jointHybridPolynomial b j (activeModeCoeffs (c j) i) x) =
      jointSiteLinear (b i)
        (fun e => siteSliceCoefficient b e.1 (c e.1) i e.2.succ (fun t => x (i.succAbove t)))
        (x i) := by
  rw [jointHybrid_sum_split_site]
  have hzero : (∑ j, siteSliceCoefficient b j (activeModeCoeffs (c j) i) i 0
      (fun t => x (i.succAbove t))) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [siteSliceCoefficient_active, if_pos rfl]
  have htail : (fun e : PhaseScoreIndex => siteSliceCoefficient b e.1
      (activeModeCoeffs (c e.1) i) i e.2.succ (fun t => x (i.succAbove t))) =
        fun e => siteSliceCoefficient b e.1 (c e.1) i e.2.succ (fun t => x (i.succAbove t)) := by
    funext e
    rw [siteSliceCoefficient_active, if_neg (Fin.succ_ne_zero _)]
  rw [hzero, htail, zero_add]

#print axioms jointHybrid_active_sum_is_site_linear
#print axioms jointHybrid_sum_split_site
end Green17.PhaseHaar
