module
public import Green17.PhaseCountableLimit
public import Mathlib.LinearAlgebra.Countable

/-! A single retraction splits every chosen phase array, and the complementary
array deck is a countable subgroup of the actual arrays, not an abstract quotient. -/
public section
open Filter Set
namespace Green17.PhaseHaar

variable {N : ℕ → ℕ} {U : Filter ℕ} {S I : Type*}
variable (r : ScalarPhaseArray N →+ boundedPhaseSubgroup N U)
variable (raw : I → S → ScalarPhaseArray N)

@[expose] def boundedPart (i : I) (s : S) : ScalarPhaseArray N := r (raw i s)
@[expose] def complementaryPart (i : I) (s : S) : ScalarPhaseArray N := raw i s - boundedPart r raw i s

@[expose] def generatedCompl : Submodule ℤ (S → ScalarPhaseArray N) :=
  Submodule.span ℤ (Set.range (complementaryPart r raw))

instance [Countable I] : Countable (generatedCompl r raw) := by
  unfold generatedCompl
  infer_instance

@[expose] def inclCompl : generatedCompl r raw →+ (S → ScalarPhaseArray N) :=
  (generatedCompl r raw).subtype.toAddMonoidHom

theorem inclCompl_injective : Function.Injective (inclCompl r raw) := Subtype.val_injective

@[expose] def generator (i : I) : generatedCompl r raw :=
  ⟨complementaryPart r raw i, Submodule.subset_span (Set.mem_range_self i)⟩

theorem boundedPart_mem (i : I) (s : S) : boundedPart r raw i s ∈ boundedPhaseSubgroup N U :=
  (r (raw i s)).property

theorem bounded_add_complementary (i : I) (s : S) :
    boundedPart r raw i s + complementaryPart r raw i s = raw i s := by
  unfold complementaryPart
  abel

theorem inclCompl_mem_ker
    (hr : r.comp (boundedPhaseSubgroup N U).subtype = AddMonoidHom.id _) :
    ∀ (g : generatedCompl r raw) (s : S), inclCompl r raw g s ∈ r.ker := by
  intro g s
  let e : (S → ScalarPhaseArray N) →+ ScalarPhaseArray N :=
    { toFun := fun a => a s, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hspan : generatedCompl r raw ≤ (r.ker.toIntSubmodule).comap e.toIntLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact phase_complement_mem_ker r hr (raw i s)
  exact hspan g.property

theorem inclCompl_anchor (o : S) (hraw : ∀ i, raw i o = 0)
    (g : generatedCompl r raw) : inclCompl r raw g o = 0 := by
  let e : (S → ScalarPhaseArray N) →+ ScalarPhaseArray N :=
    { toFun := fun a => a o, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hspan : generatedCompl r raw ≤ e.toIntLinearMap.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change raw i o - (r (raw i o) : ScalarPhaseArray N) = 0
    simp [hraw]
  exact hspan g.property

#print axioms inclCompl_mem_ker
#print axioms inclCompl_anchor
end Green17.PhaseHaar
