module
public import Green17.InfinitePrefixScores
public import Green17.LpVectorWeakLaw

public section
open MeasureTheory Filter
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17.PrefixHitting Green17.SymmetricChaos

variable {R : Type*} [MeasurableSpace R] (γ : Measure R) [IsProbabilityMeasure γ]

@[expose] noncomputable def infinitePrefixLp (b : Bool) (n : ℕ)
    (a : (Fin n → Fin 3) → R → ℝ) (ha : ∀ h, MemLp (a h) 2 γ) :
    (RoleRawSpace R b) →₂[roleRawProd γ b] ℝ :=
  (infinitePrefixScore_memLp γ b n a ha).toLp _

theorem infinitePrefixLp_ae (b : Bool) (n : ℕ)
    (a : (Fin n → Fin 3) → R → ℝ) (ha : ∀ h, MemLp (a h) 2 γ) :
    (infinitePrefixLp γ b n a ha : RoleRawSpace R b → ℝ) =ᵐ[roleRawProd γ b]
      infinitePrefixScore b n a :=
  (infinitePrefixScore_memLp γ b n a ha).coeFn_toLp

theorem infinitePrefixLp_norm_sq (b : Bool) (n : ℕ)
    (a : (Fin n → Fin 3) → R → ℝ) (ha : ∀ h, MemLp (a h) 2 γ) :
    ‖infinitePrefixLp γ b n a ha‖^2 = ∑ h, ∫ r, (a h r)^2 ∂γ := by
  rw [lp2_norm_sq_eq_integral_sq]
  calc
    _ = ∫ x, (infinitePrefixScore b n a x)^2 ∂roleRawProd γ b :=
      integral_congr_ae ((infinitePrefixLp_ae γ b n a ha).fun_comp (fun x => x^2))
    _ = _ := by
      let p := infinitePrefixScore_head_transport γ b n
      let g (x : (Fin n → RoleHybridSite b) × R) :=
        (∑ h, physicalHeadScore (fun _ : Fin n => b) h x.1 * a h x.2)^2
      have hg : AEStronglyMeasurable g ((Measure.pi fun _ : Fin n => roleHybridSiteMeasure b).prod γ) :=
        ((memLp_separated_sum _ _ _ _ (physicalHeadScore_memLp (fun _ : Fin n => b)) ha).aestronglyMeasurable.pow 2)
      change (∫ x, g ((rawPrefix n x.2),x.1) ∂roleRawProd γ b) = _
      rw [← integral_map p.aemeasurable (p.map_eq.symm ▸ hg),p.map_eq]
      exact finiteHead_integral_sq _ γ _ a (physicalHeadScore_memLp _) ha (physicalHeadScore_gram _)

theorem infinitePrefixLp_padding (b : Bool) {m n : ℕ} (hm : m ≤ n)
    (a : (Fin m → Fin 3) → R → ℝ) (ha : ∀ h, MemLp (a h) 2 γ) :
    infinitePrefixLp γ b m a ha =
      infinitePrefixLp γ b n (extendPrefixCoefficient hm a) (extendPrefixCoefficient_memLp γ hm a ha) := by
  apply Lp.ext
  apply (infinitePrefixLp_ae γ b m a ha).trans
  rw [infinitePrefixScore_padding b hm a]
  exact (infinitePrefixLp_ae γ b n _ _).symm

theorem infinitePrefixLp_sub (b : Bool) (n : ℕ)
    (a c : (Fin n → Fin 3) → R → ℝ) (ha : ∀ h, MemLp (a h) 2 γ) (hc : ∀ h, MemLp (c h) 2 γ) :
    infinitePrefixLp γ b n a ha - infinitePrefixLp γ b n c hc =
      infinitePrefixLp γ b n (fun h x => a h x - c h x) (fun h => (ha h).sub (hc h)) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (infinitePrefixLp γ b n a ha) (infinitePrefixLp γ b n c hc),
    infinitePrefixLp_ae γ b n a ha, infinitePrefixLp_ae γ b n c hc, infinitePrefixLp_ae γ b n
      (fun h x => a h x - c h x) (fun h => (ha h).sub (hc h))] with x hx hxa hxc hxd
  rw [hx]
  change infinitePrefixLp γ b n a ha x - infinitePrefixLp γ b n c hc x = _
  rw [hxa,hxc,hxd]
  unfold infinitePrefixScore
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => (mul_sub _ _ _).symm

/-- The two infinite product spaces have exactly the same L² distances
between finite multilinear approximants with the same residual coefficients. -/
theorem infinitePrefixLp_isometry_dist (b b' : Bool) {m n : ℕ} (hm : m ≤ n)
    (a : (Fin m → Fin 3) → R → ℝ) (c : (Fin n → Fin 3) → R → ℝ)
    (ha : ∀ h, MemLp (a h) 2 γ) (hc : ∀ h, MemLp (c h) 2 γ) :
    dist (infinitePrefixLp γ b m a ha) (infinitePrefixLp γ b n c hc) =
      dist (infinitePrefixLp γ b' m a ha) (infinitePrefixLp γ b' n c hc) := by
  rw [infinitePrefixLp_padding γ b hm a ha,infinitePrefixLp_padding γ b' hm a ha]
  simp only [dist_eq_norm,infinitePrefixLp_sub]
  have he (d : Bool) := infinitePrefixLp_norm_sq γ d n
    (fun h x => extendPrefixCoefficient hm a h x - c h x)
    (fun h => (extendPrefixCoefficient_memLp γ hm a ha h).sub (hc h))
  have heq := (he b).trans (he b').symm
  nlinarith [norm_nonneg (infinitePrefixLp γ b n
      (fun h x => extendPrefixCoefficient hm a h x - c h x)
      (fun h => (extendPrefixCoefficient_memLp γ hm a ha h).sub (hc h))),
    norm_nonneg (infinitePrefixLp γ b' n
      (fun h x => extendPrefixCoefficient hm a h x - c h x)
      (fun h => (extendPrefixCoefficient_memLp γ hm a ha h).sub (hc h)))]

#print axioms infinitePrefixLp_isometry_dist
end Green17.PhaseHaar
