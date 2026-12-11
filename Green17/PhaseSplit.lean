module

public import Mathlib.Algebra.Category.Grp.Injective

/-!
# Scalar phase splitting

The algebraic splitting underlying Section 3 of the written proof. This
does not construct the bounded-energy subgroup or prove the counting theorem.
-/

public section

namespace Green17

/-- A divisible additive subgroup admits a retraction from the ambient group. -/
theorem exists_phase_retraction {B : Type*} [AddCommGroup B]
    (E : AddSubgroup B) [DivisibleBy E ℤ] :
    ∃ r : B →+ E, r.comp E.subtype = AddMonoidHom.id E := by
  exact (Module.Baer.of_divisible E).extension_property_addMonoidHom
    E.subtype Subtype.val_injective (AddMonoidHom.id E)

/-- The retraction gives a complementary part, whose image under the retraction vanishes. -/
theorem phase_complement_mem_ker {B : Type*} [AddCommGroup B]
    {E : AddSubgroup B} (r : B →+ E) (hr : r.comp E.subtype = AddMonoidHom.id E)
    (x : B) : x - (r x : B) ∈ r.ker := by
  have h : r (r x : B) = r x := DFunLike.congr_fun hr (r x)
  simp [AddMonoidHom.mem_ker, map_sub, h]

/-- A local relation that lands in both the energy subgroup and the complementary kernel
vanishes exactly. -/
theorem phase_relation_eq_zero {B : Type*} [AddCommGroup B]
    {E : AddSubgroup B} (r : B →+ E) (hr : r.comp E.subtype = AddMonoidHom.id E)
    {x : B} (hE : x ∈ E) (hK : x ∈ r.ker) : x = 0 := by
  have h : r x = (⟨x, hE⟩ : E) := DFunLike.congr_fun hr ⟨x, hE⟩
  exact congrArg Subtype.val (h.symm.trans (AddMonoidHom.mem_ker.mp hK))

/-- In a ternary relation, diagonal support makes the sums of the three role phases vanish
on every alphabet symbol once the joint relations are exact. -/
theorem diagonal_phase_relation {Sg B : Type*} [AddCommGroup B]
    (S : Set (Sg × Sg × Sg)) (a b c : Sg → B)
    (hdiag : ∀ x, (x, x, x) ∈ S)
    (hrel : ∀ p ∈ S, a p.1 + b p.2.1 + c p.2.2 = 0) :
    a + b + c = 0 := by
  funext x
  exact hrel (x, x, x) (hdiag x)

end Green17
