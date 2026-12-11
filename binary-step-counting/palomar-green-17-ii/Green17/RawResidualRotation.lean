module
public import Green17.RawRotationCoordinates

public section
open Filter
open scoped InnerProductSpace BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.HilbertUltra

variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) {J : Type*} (s : J → ∀ i, S i)

local notation "E" => GradeLimit (fun i => S i × Fin 2) U 1
local notation "T" => ternaryLimitRotation S U 1

@[expose] noncomputable def rawScoreSpan : Submodule ℝ E :=
  Submodule.span ℝ (Set.range fun p : J × Fin 2 =>
    gradeClass _ U 1 (physicalRawPrimitive S (s p.1) p.2))

theorem rawScoreSpan_mem {j : J} {b : Fin 2} :
    gradeClass _ U 1 (physicalRawPrimitive S (s j) b) ∈ rawScoreSpan S U s :=
  Submodule.subset_span ⟨(j,b),rfl⟩

theorem rawScoreSpan_rotation {x : E} (hx : x ∈ rawScoreSpan S U s) :
    T x ∈ rawScoreSpan S U s := by
  refine Submodule.span_induction (p := fun y _ => T y ∈ rawScoreSpan S U s)
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨⟨j,b⟩,rfl⟩
    rw [ternaryLimitRotation_physicalRawPrimitive]
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (rawScoreSpan_mem S U s)
  · simp
  · intro y z _ _ hy hz
    simpa only [map_add] using Submodule.add_mem _ hy hz
  · intro c y _ hy
    simpa only [map_smul] using Submodule.smul_mem (rawScoreSpan S U s) c hy

theorem rawScoreSpan_rotation_pow (k : ℕ) {x : E} (hx : x ∈ rawScoreSpan S U s) :
    (T ^ k) x ∈ rawScoreSpan S U s := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ',ContinuousLinearMap.mul_apply]
    exact rawScoreSpan_rotation S U s ih

/-- The degree-one residual orthogonal to all raw scores stays orthogonal after
every role rotation; this is the requisite cross-role zero covariance. -/
theorem rawScoreSpan_orthogonal_rotation (hU : (U : Filter ℕ) ≤ atTop)
    {x : E} (hx : x ∈ (rawScoreSpan S U s)ᗮ) :
    T x ∈ (rawScoreSpan S U s)ᗮ := by
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro y hy
  rw [← ContinuousLinearMap.adjoint_inner_left, ternaryLimitRotation_adjoint S U hU]
  exact hx _ (rawScoreSpan_rotation_pow S U s 5 hy)

#print axioms rawScoreSpan_orthogonal_rotation
end Green17.PhaseHaar
