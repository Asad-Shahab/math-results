module
public import Green17.RawResidualRotation
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

public section
open Filter
open scoped InnerProductSpace
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.HilbertUltra

variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) {J : Type*} (s : J → ∀ i, S i)

local notation "E" => GradeLimit (fun i => S i × Fin 2) U 1
local notation "T" => ternaryLimitRotation S U 1
local notation "K" => rawScoreSpan S U s

@[expose] noncomputable def physicalRawResidual : E →L[ℝ] E :=
  Kᗮ.starProjection

theorem physicalRawResidual_decompose (z : E) :
    physicalRawResidual S U s z + (Submodule.topologicalClosure K).starProjection z = z := by
  unfold physicalRawResidual
  let V := Submodule.topologicalClosure K
  have hz : z - V.starProjection z ∈ Kᗮ :=
    Submodule.orthogonal_closure K ▸ V.sub_starProjection_mem_orthogonal z
  have hv : V.starProjection z ∈ (Kᗮ)ᗮ := by
    rw [Submodule.orthogonal_orthogonal_eq_closure]
    exact (V.orthogonalProjectionOnto z).property
  have he := Submodule.eq_starProjection_of_mem_orthogonal' hz hv
      (sub_add_cancel z (V.starProjection z)).symm
  change Kᗮ.starProjection z + V.starProjection z = z
  rw [he,sub_add_cancel]

theorem physicalRawResidual_rotate_orthogonal
    (hU : (U : Filter ℕ) ≤ atTop) (z : E) (k : ℕ) :
    (T ^ k) (physicalRawResidual S U s z) ∈ Kᗮ := by
  induction k with
  | zero =>
    simpa only [pow_zero, ContinuousLinearMap.one_apply, physicalRawResidual, Submodule.starProjection_apply] using
      (Kᗮ.orthogonalProjectionOnto z).property
  | succ k ih =>
    rw [pow_succ',ContinuousLinearMap.mul_apply]
    exact rawScoreSpan_orthogonal_rotation S U s hU ih

theorem physicalRawResidual_cross (hU : (U : Filter ℕ) ≤ atTop) (z : E) (k : ℕ)
    (j : J) (b : Fin 2) :
    ⟪gradeClass _ U 1 (physicalRawPrimitive S (s j) b),
      (T ^ k) (physicalRawResidual S U s z)⟫_ℝ = 0 :=
  (Submodule.mem_orthogonal _ _).mp (physicalRawResidual_rotate_orthogonal S U s hU z k)
    _ (rawScoreSpan_mem S U s)

#print axioms physicalRawResidual_decompose
#print axioms physicalRawResidual_cross
end Green17.PhaseHaar
