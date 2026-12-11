module
public import Green17.TernaryPrimitivePrefixSplit
public import Green17.TernaryPrimitiveCommonFloor
public import Green17.GaussianPrefix

public section
open Filter WithLp
open scoped InnerProductSpace BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.ReducingPrefix

variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) (d : ℕ)

set_option maxHeartbeats 1200000 in
include hU in
/-- Choose a genuinely finite primitive basis with unit covariance, rather
than applying the full-support argument to redundant orbit labels. -/
theorem exists_normalizedRolePrefix_basis
    (v : ℕ → GradeLimit (fun i => S i × Fin 2) U d)
    (hv : ∀ n, v n ∈ rolePrimitiveSpace S U d) (m : ℕ) :
    ∃ (n : ℕ) (A : Fin n → GradeFamilies (fun i => S i × Fin 2) d),
      (∀ j, gradeClass _ U d (A j) ∈ ternaryRolePrefix S U d v m) ∧
      (∀ j, gradeClass _ U d (A j) ∈ rolePrimitiveSpace S U d) ∧
      (∀ j k, primitivePairCovariance _ U (A j) (A k) = if j=k then 1 else 0) ∧
      ∀ x ∈ ternaryRolePrefix S U d v m, ∃ c : Fin n → ℝ,
        x = ∑ j, c j • gradeClass _ U d (A j) := by
  let P := ternaryRolePrefix S U d v m
  letI : FiniteDimensional ℝ P := sixOrbitPrefix_finite (ternaryLimitRotation S U d) v m
  let n := Module.finrank ℝ P
  let b := stdOrthonormalBasis ℝ P
  let s := Real.sqrt (d.factorial : ℝ)
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs2 : s^2 = (d.factorial : ℝ) := Real.sq_sqrt (by positivity)
  have hsInv : (d.factorial : ℝ) * (s⁻¹*s⁻¹) = 1 := by
    rw [← hs2]
    field_simp
  have hb (j : Fin n) :
      ∃ B : GradeFamilies (fun i => S i × Fin 2) d, gradeClass _ U d B = (b j).val :=
    HilbertUltra.familyClass_surjective (ternaryRoleGrade S d) U hU ((b j).val)
  choose B hB using hb
  let A (j : Fin n) := s⁻¹ • B j
  have hA (j : Fin n) : gradeClass _ U d (A j) = s⁻¹ • (b j).val := by
    have h := map_smul (HilbertUltra.familyClassLinear (ternaryRoleGrade S d) U) s⁻¹ (B j)
    change gradeClass _ U d (A j) = s⁻¹ • gradeClass _ U d (B j) at h
    rw [hB] at h
    exact h
  have hp (j : Fin n) : gradeClass _ U d (A j) ∈ P := by
    rw [hA]
    exact Submodule.smul_mem P _ (b j).property
  refine ⟨n,A,hp,fun j => ternaryRolePrefix_le_primitive S U hU d v hv m (hp j),?_,?_⟩
  · intro j k
    have horth : ⟪(b j).val,(b k).val⟫_ℝ = if j=k then 1 else 0 :=
      (orthonormal_iff_ite.mp b.orthonormal) j k
    rw [primitivePairCovariance_same_grade,hA,hA,
      real_inner_smul_left (b j).val (s⁻¹ • (b k).val) s⁻¹,
      real_inner_smul_right (b j).val (b k).val s⁻¹,horth]
    by_cases h : j=k
    · simp only [h,ite_true,mul_one]
      exact hsInv
    · simp [h]
  · intro x hx
    let y : P := ⟨x,hx⟩
    refine ⟨fun j => s * (b.repr y).ofLp j,?_⟩
    have hsum := congrArg Subtype.val (b.sum_repr y)
    have he : x = ∑ j, (b.repr y).ofLp j • (b j).val := by
      symm
      simpa only [Submodule.coe_sum,Submodule.coe_smul] using hsum
    rw [he]
    apply Finset.sum_congr rfl
    intro j _
    let c : ℝ := (b.repr y).ofLp j
    let z := (b j).val
    change c • z = (s*c) • gradeClass _ U d (A j)
    have hec : c = (s*c)*s⁻¹ := by field_simp
    calc
      _ = ((s*c)*s⁻¹) • z := congrArg (fun r : ℝ => r • z) hec
      _ = (s*c) • (s⁻¹ • z) := (smul_smul (s*c) s⁻¹ z).symm
      _ = _ := congrArg (fun w => (s*c) • w) (hA j).symm

#print axioms exists_normalizedRolePrefix_basis
end Green17.PhaseHaar
