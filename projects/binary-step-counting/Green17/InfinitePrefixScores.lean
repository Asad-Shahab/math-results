module
public import Green17.ProductL2Scores
public import Green17.PrefixModeExtension
public import Green17.PhysicalPrefixExpectation

public section
open MeasureTheory Filter
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17.PrefixHitting

instance : IsProbabilityMeasure ternaryRoleMeasure := by
  rw [← ternaryPhase_role_marginal 0]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr inferInstance

instance (b : Bool) : IsProbabilityMeasure (roleHybridSiteMeasure b) := by
  cases b
  · exact inferInstanceAs (IsProbabilityMeasure ternaryRoleMeasure)
  · exact inferInstanceAs (IsProbabilityMeasure gaussianPairMeasure)

variable {R : Type*} [MeasurableSpace R] (γ : Measure R) [IsProbabilityMeasure γ]

abbrev RoleRawSpace (R : Type*) (b : Bool) := R × (ℕ → RoleHybridSite b)

@[expose] noncomputable def roleRawProd (b : Bool) : Measure (RoleRawSpace R b) :=
  γ.prod (Measure.infinitePi fun _ : ℕ => roleHybridSiteMeasure b)

instance (b : Bool) : IsProbabilityMeasure (roleRawProd γ b) := by
  unfold roleRawProd
  infer_instance

@[expose] noncomputable def infinitePrefixScore (b : Bool) (n : ℕ)
    (a : (Fin n → Fin 3) → R → ℝ) (x : RoleRawSpace R b) : ℝ :=
  ∑ h, physicalHeadScore (fun _ : Fin n => b) h (rawPrefix n x.2) * a h x.1

theorem infinitePrefixScore_head_transport (b : Bool) (n : ℕ) :
    MeasurePreserving (fun x : RoleRawSpace R b => (rawPrefix n x.2,x.1))
      (roleRawProd γ b) ((Measure.pi fun _ : Fin n => roleHybridSiteMeasure b).prod γ) := by
  have hp : MeasurePreserving (rawPrefix (B := RoleHybridSite b) n)
      (Measure.infinitePi fun _ : ℕ => roleHybridSiteMeasure b)
      (Measure.pi fun _ : Fin n => roleHybridSiteMeasure b) :=
    ⟨measurable_rawPrefix n,infiniteRawPrefix_map _ n⟩
  exact (Measure.measurePreserving_swap (μ := γ) (ν := Measure.pi fun _ : Fin n => roleHybridSiteMeasure b)).comp
    ((MeasurePreserving.id γ).prod hp)

set_option maxHeartbeats 600000 in
theorem infinitePrefixScore_memLp (b : Bool) (n : ℕ)
    (a : (Fin n → Fin 3) → R → ℝ) (ha : ∀ h, MemLp (a h) 2 γ) :
    MemLp (infinitePrefixScore b n a) 2 (roleRawProd γ b) := by
  let σ : Measure (Fin n → RoleHybridSite b) := Measure.pi fun _ : Fin n => roleHybridSiteMeasure b
  let f (q : (Fin n → RoleHybridSite b) × R) : ℝ :=
    ∑ k, physicalHeadScore (fun _ : Fin n => b) k q.1 * a k q.2
  have H : MemLp f 2 (σ.prod γ) :=
    memLp_separated_sum σ γ (physicalHeadScore (fun _ : Fin n => b)) a
      (physicalHeadScore_memLp (fun _ : Fin n => b)) ha
  have hp := infinitePrefixScore_head_transport γ b n
  change MemLp (f ∘ (fun x : RoleRawSpace R b => (rawPrefix n x.2,x.1))) 2 (roleRawProd γ b)
  exact H.comp_measurePreserving hp

theorem infinitePrefixScore_padding (b : Bool) {m n : ℕ} (hm : m ≤ n)
    (a : (Fin m → Fin 3) → R → ℝ) :
    infinitePrefixScore b m a = infinitePrefixScore b n (extendPrefixCoefficient hm a) := by
  funext x
  exact (extendPrefixPolynomial_eq hm (roleHybridSiteMode b) (roleHybridSiteMode_zero b) a x.1 x.2).symm

theorem extendPrefixCoefficient_memLp {m n : ℕ} (hm : m ≤ n)
    (a : (Fin m → Fin 3) → R → ℝ) (ha : ∀ h, MemLp (a h) 2 γ) (w : Fin n → Fin 3) :
    MemLp (extendPrefixCoefficient hm a w) 2 γ := by
  by_cases hw : w ∈ Set.range (extendPrefixMode hm)
  · obtain ⟨p,rfl⟩ := hw
    rw [extendPrefixCoefficient_at]
    exact ha _
  · rw [extendPrefixCoefficient_zero hm a w hw]
    exact MemLp.zero

#print axioms infinitePrefixScore_memLp
#print axioms infinitePrefixScore_padding
end Green17.PhaseHaar
