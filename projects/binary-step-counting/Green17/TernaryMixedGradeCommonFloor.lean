module
public import Green17.TernaryPrimitiveCommonFloor
public import Green17.MatrixPSDFibers

public section
open Filter Matrix
open scoped MatrixOrder
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable {J : Type*} [Fintype J] [DecidableEq J]

theorem ternaryRoleImage_transport {d e : ℕ} (h : d=e)
    (j : Fin 3) (a : GradeFamilies (fun i => S i × Fin 2) d) :
    transportGradeFamilies _ h (ternaryRoleImage S j a) =
      ternaryRoleImage S j (transportGradeFamilies _ h a) := by
  subst e
  rfl

/-- A finite mixed-grade catalogue has a single positive common covariance
floor 2^(-D), where D bounds every physical degree used in the catalogue. -/
theorem ternaryMixedGradeCovariance_common_floor (U : Ultrafilter ℕ) (D : ℕ)
    (g : J → Fin (D+1)) (r : J → Fin 3)
    (a : ∀ j, GradeFamilies (fun i => S i × Fin 2) (g j).val) :
    (Matrix.of (fun j k => primitivePairCovariance _ U
      (ternaryRoleImage S (r j) (a j)) (ternaryRoleImage S (r k) (a k))) -
      ((1/2 : ℝ)^D) • Matrix.of (fun j k => primitivePairCovariance _ U (a j) (a k))).PosSemidef := by
  apply matrix_posSemidef_of_fiberBlocks g
  · intro j k hjk
    have he : (g k).val ≠ (g j).val := fun h => hjk ((Fin.ext h).symm)
    simp [primitivePairCovariance,he]
  · intro d
    let T := {j : J // g j = d}
    let b (j : T) := transportGradeFamilies (fun i => S i × Fin 2) (congrArg Fin.val j.property) (a j.val)
    have hq : (1/2 : ℝ)^D ≤ (1/2 : ℝ)^d.val :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h := ternaryPrimitiveCovariance_common_floor S U d.val
      (fun j : T => r j.val) b ((1/2 : ℝ)^D) hq
    convert h using 1
    ext j k
    simp only [Matrix.submatrix_apply,Matrix.sub_apply,Matrix.of_apply,Matrix.smul_apply]
    have he1 : primitivePairCovariance (fun i => S i × Fin 2) U (a j.val) (a k.val) =
        primitivePairCovariance (fun i => S i × Fin 2) U (b j) (b k) :=
      (primitivePairCovariance_transport _ U _ _ (congrArg Fin.val j.property) (congrArg Fin.val k.property)).symm
    have he2 : primitivePairCovariance (fun i => S i × ternaryPhaseSupport) U
        (ternaryRoleImage S (r j.val) (a j.val)) (ternaryRoleImage S (r k.val) (a k.val)) =
        primitivePairCovariance (fun i => S i × ternaryPhaseSupport) U
          (ternaryRoleImage S (r j.val) (b j)) (ternaryRoleImage S (r k.val) (b k)) := by
      have he := (primitivePairCovariance_transport (fun i => S i × ternaryPhaseSupport) U
        (ternaryRoleImage S (r j.val) (a j.val)) (ternaryRoleImage S (r k.val) (a k.val))
        (congrArg Fin.val j.property) (congrArg Fin.val k.property)).symm
      rw [ternaryRoleImage_transport,ternaryRoleImage_transport] at he
      exact he
    rw [he1,he2]

#print axioms ternaryMixedGradeCovariance_common_floor
end Green17.PhaseHaar
