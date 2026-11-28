module
public import Green17.PhysicalRawOrthonormal
public import Green17.RawClosedSpanExpansion

public section
open Filter
open scoped Topology InnerProductSpace
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.HilbertUltra

variable (N : ℕ → ℕ) (hN : ∀ i, 0 < N i) (U : Ultrafilter ℕ)
variable (hU : (U : Filter ℕ) ≤ atTop) (hGrow : Tendsto N (U : Filter ℕ) atTop)
variable {m : ℕ} (a : GradeFamilies (fun i => Fin (N i) × Fin 2) 1)
include hU hGrow

theorem globalPhysicalRawVector_complement_orthogonal
    (ha : ∀ᶠ i in (U : Filter ℕ), gradeSiteSupported (physicalTailSites N m i) (a.val i))
    (p : ℕ × Fin 2) (hp : p.1 < m) :
    ⟪globalPhysicalRawVector N hN U p,gradeClass _ U 1 a⟫_ℝ = 0 := by
  let S := fun i => Fin (N i)
  let b := physicalRawPrimitive S (globalPhysicalSite N hN p.1) p.2
  have H := physicalRawPrimitive_complement_covariance S U (globalPhysicalSite N hN p.1)
    (physicalTailSites N m) p.2 a 0 0 (by
      filter_upwards [ha, (tendsto_atTop.1 hGrow) m] with i hai hi
      have hpi := hp.trans_le hi
      refine ⟨?_,hai⟩
      change ¬m ≤ (globalPhysicalSite N hN p.1 i).val
      rw [globalPhysicalSite,dite_eq_left hpi]
      exact Nat.not_le_of_lt hp)
  rw [primitivePairCovariance_same_grade] at H
  change (Nat.factorial 1 : ℝ) * ⟪gradeClass _ U 1 (ternaryRoleImage S 0 b),
    gradeClass _ U 1 (ternaryRoleImage S 0 a)⟫_ℝ = 0 at H
  rw [ternaryLimitRole_crossInner S U hU] at H
  simpa only [Nat.factorial_one,Nat.cast_one,one_mul,roleDamping,roleRotationPower,ite_true,
    pow_zero, ContinuousLinearMap.one_apply, b, globalPhysicalRawVector] using H

/-- Every degree-one complement primitive is the same residual plus a series
in only the later raw sites. This is the tail-support property needed for
replacing an increasing number of Gaussian sites by genuine ternary sites. -/
theorem globalPhysicalRawVector_complement_hasSum
    (ha : ∀ᶠ i in (U : Filter ℕ), gradeSiteSupported (physicalTailSites N m i) (a.val i)) :
    HasSum (fun p : ℕ × Fin 2 => if m ≤ p.1 then
      ⟪globalPhysicalRawVector N hN U p,gradeClass _ U 1 a⟫_ℝ •
        globalPhysicalRawVector N hN U p else 0)
      (gradeClass _ U 1 a - physicalRawResidual (fun i => Fin (N i)) U
        (fun p : ℕ => globalPhysicalSite N hN p) (gradeClass _ U 1 a)) := by
  let v := globalPhysicalRawVector N hN U
  let z := gradeClass _ U 1 a
  let S := fun i => Fin (N i)
  let s := fun p : ℕ => globalPhysicalSite N hN p
  have H := rawClosedSpan_hasSum_subtype v (globalPhysicalRawVector_orthonormal N hN U hGrow) z
    (fun p => m ≤ p.1) (fun p hp =>
      globalPhysicalRawVector_complement_orthogonal N hN U hU hGrow a ha p (Nat.lt_of_not_ge hp))
  have hh := physicalRawResidual_decompose S U s z
  have he : (rawScoreSpan S U s).topologicalClosure.starProjection z =
      z - physicalRawResidual S U s z := by
    apply eq_sub_of_add_eq
    rwa [add_comm]
  have hg : (Submodule.span ℝ (Set.range v)) = rawScoreSpan S U s := rfl
  rw [hg, he] at H
  exact H

#print axioms globalPhysicalRawVector_complement_hasSum
end Green17.PhaseHaar
