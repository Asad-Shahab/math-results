module
public import Green17.TernaryLimitCommonFloor

public section
open Filter Matrix
open scoped BigOperators MatrixOrder InnerProductSpace
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable {J : Type*} [Fintype J] [DecidableEq J]

theorem primitivePairCovariance_same_grade {I : Type*} (ιs : I → Type*)
    [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
    (U : Ultrafilter I) (d : ℕ) (a b : GradeFamilies ιs d) :
    primitivePairCovariance ιs U a b =
      (d.factorial : ℝ) * ⟪gradeClass _ U d a,gradeClass _ U d b⟫_ℝ := by
  simp only [primitivePairCovariance,dite_eq_left rfl,primitiveCovarianceLimit]
  rfl

/-- The common floor for primitive covariances includes their actual factorial
normalization. Any smaller common coefficient is valid as well. -/
theorem ternaryPrimitiveCovariance_common_floor (U : Ultrafilter ℕ) (d : ℕ)
    (r : J → Fin 3) (a : J → GradeFamilies (fun i => S i × Fin 2) d)
    (c : ℝ) (hc : c ≤ (1/2 : ℝ)^d) :
    (Matrix.of (fun j k => primitivePairCovariance _ U
      (ternaryRoleImage S (r j) (a j)) (ternaryRoleImage S (r k) (a k))) -
      c • Matrix.of (fun j k => primitivePairCovariance _ U (a j) (a k))).PosSemidef := by
  let G := Matrix.of (fun j k => primitivePairCovariance _ U
    (ternaryRoleImage S (r j) (a j)) (ternaryRoleImage S (r k) (a k)))
  let Q := Matrix.of (fun j k => primitivePairCovariance _ U (a j) (a k))
  let t := (1/2 : ℝ)^d
  have h1 : (G - t • Q).PosSemidef := by
    convert (ternaryLimitGram_common_floor S U d r a).smul
      (show 0 ≤ (d.factorial : ℝ) by positivity) using 1
    ext j k
    simp only [G,Q,t,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.of_apply,
      primitivePairCovariance_same_grade]
    ring
  have hQ : Q.PosSemidef :=
    primitive_covariance_posSemidef (fun i => S i × Fin 2) U (fun _ : J => d) a
  have h2 := hQ.smul (sub_nonneg.mpr hc : 0 ≤ t-c)
  have he : G - t • Q + (t-c) • Q = G-c • Q := by ext; simp; ring
  exact he ▸ h1.add h2

#print axioms ternaryPrimitiveCovariance_common_floor
end Green17.PhaseHaar
