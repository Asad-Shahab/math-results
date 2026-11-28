module
public import Green17.RawResidualProjection
public import Green17.HilbertUltraRepresentatives
public import Green17.TernaryPrimitiveCommonFloor

public section
open Filter MeasureTheory
open scoped InnerProductSpace
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.HilbertUltra

variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
variable {J : Type*} (s : J → ∀ i, S i)

@[expose] noncomputable def physicalResidualFamily {d : ℕ}
    (a : GradeFamilies (fun i => S i × Fin 2) d) : GradeFamilies (fun i => S i × Fin 2) d := by
  by_cases h : d = 1
  · subst d
    exact Classical.choose (familyClass_surjective _ U hU
      (physicalRawResidual S U s (gradeClass _ U 1 a)))
  · exact a

theorem physicalResidualFamily_one
    (a : GradeFamilies (fun i => S i × Fin 2) 1) :
    gradeClass _ U 1 (physicalResidualFamily S U hU s a) =
      physicalRawResidual S U s (gradeClass _ U 1 a) := by
  unfold physicalResidualFamily
  simp only [dite_true]
  exact Classical.choose_spec (familyClass_surjective _ U hU
    (physicalRawResidual S U s (gradeClass _ U 1 a)))

theorem physicalResidualFamily_ne_one {d : ℕ} (hd : d ≠ 1)
    (a : GradeFamilies (fun i => S i × Fin 2) d) :
    physicalResidualFamily S U hU s a = a := by
  simp [physicalResidualFamily,hd]

theorem physicalResidualFamily_primitive {d : ℕ}
    (a : GradeFamilies (fun i => S i × Fin 2) d)
    (ha : gradeClass _ U d a ∈ rolePrimitiveSpace S U d) :
    gradeClass _ U d (physicalResidualFamily S U hU s a) ∈ rolePrimitiveSpace S U d := by
  by_cases hd : d = 1
  · subst d
    exact degree_one_is_primitive _ U _
  · simpa only [physicalResidualFamily_ne_one S U hU s hd] using ha

/-- Embedding the actual raw-subtracted representatives in the same Gaussian
catalogue makes them orthogonal to the entire raw process, not just one role. -/
theorem physicalResidualFamily_cross_raw {d : ℕ}
    (a : GradeFamilies (fun i => S i × Fin 2) d) (p : J) (b : Fin 2) (j l : Fin 3) :
    primitivePairCovariance _ U (ternaryRoleImage S j (physicalRawPrimitive S (s p) b))
      (ternaryRoleImage S l (physicalResidualFamily S U hU s a)) = 0 := by
  by_cases hd : d = 1
  · subst d
    rw [primitivePairCovariance_same_grade,ternaryLimitRole_crossInner S U hU,
      physicalResidualFamily_one,physicalRawResidual_cross S U s hU,mul_zero,mul_zero]
  · unfold primitivePairCovariance
    rw [dite_eq_right hd]

#print axioms physicalResidualFamily_cross_raw
end Green17.PhaseHaar
