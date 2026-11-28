module
public import Green17.PhaseEmpiricalLimit
public import Mathlib.SetTheory.Cardinal.Free
public import Green17.TernaryNoiseModes

public section
open MeasureTheory Filter Set
open scoped BigOperators Topology
namespace Green17.PhaseHaar

variable {J : Type*} [Countable J] {N : ℕ → ℕ} (U : Ultrafilter ℕ)
variable (A : J → Fin 3 → ScalarPhaseArray N)
variable (r : ScalarPhaseArray N →+ boundedPhaseSubgroup N (U : Filter ℕ))
variable (hr : r.comp (boundedPhaseSubgroup N (U : Filter ℕ)).subtype =
  AddMonoidHom.id (boundedPhaseSubgroup N (U : Filter ℕ)))
local notation "E" => boundedPhaseSubgroup N (U : Filter ℕ)

@[expose] def boundedPhaseFamily (j : J) (s : Fin 3) : ScalarPhaseArray N :=
  (r (A j s)).val

@[expose] def complementaryPhaseFamily (j : J) (s : Fin 3) : ScalarPhaseArray N :=
  A j s - boundedPhaseFamily U A r j s

@[expose] def complementaryPhaseLift : FreeAbelianGroup J →+ (Fin 3 → ScalarPhaseArray N) :=
  FreeAbelianGroup.lift (complementaryPhaseFamily U A r)

abbrev ComplementPhaseGroup := (complementaryPhaseLift U A r).range

@[expose] def complementPhaseInclusion :
    ComplementPhaseGroup U A r →+ (Fin 3 → ScalarPhaseArray N) :=
  (complementaryPhaseLift U A r).range.subtype

theorem complementPhaseInclusion_injective : Function.Injective (complementPhaseInclusion U A r) :=
  Subtype.val_injective

instance complementPhaseGroup_countable : Countable (ComplementPhaseGroup U A r) :=
  (AddMonoidHom.rangeRestrict_surjective (complementaryPhaseLift U A r)).countable

@[expose] def complementPhaseIndex (j : J) : ComplementPhaseGroup U A r :=
  (complementaryPhaseLift U A r).rangeRestrict (FreeAbelianGroup.of j)

theorem complementPhaseIndex_apply (j : J) (s : Fin 3) :
    complementPhaseInclusion U A r (complementPhaseIndex U A r j) s =
      complementaryPhaseFamily U A r j s := by
  change complementaryPhaseLift U A r (FreeAbelianGroup.of j) s = _
  simp [complementaryPhaseLift]

include hr in
theorem complementPhaseInclusion_ker (g : ComplementPhaseGroup U A r) (s : Fin 3) :
    complementPhaseInclusion U A r g s ∈ r.ker := by
  obtain ⟨g,hg⟩ := g
  obtain ⟨q,rfl⟩ := hg
  change complementaryPhaseLift U A r q s ∈ r.ker
  induction q using FreeAbelianGroup.induction_on with
  | zero => simp
  | of j =>
    rw [show complementaryPhaseLift U A r (FreeAbelianGroup.of j) s =
      complementaryPhaseFamily U A r j s from complementPhaseIndex_apply U A r j s]
    exact phase_complement_mem_ker r hr (A j s)
  | neg q ih =>
    rw [map_neg, Pi.neg_apply]
    exact r.ker.neg_mem ih
  | add p q hp hq =>
    rw [map_add,Pi.add_apply]
    exact r.ker.add_mem hp hq

theorem complementPhaseInclusion_anchor (hA : ∀ j, A j 0 = 0)
    (g : ComplementPhaseGroup U A r) :
    complementPhaseInclusion U A r g 0 = 0 := by
  obtain ⟨g,hg⟩ := g
  obtain ⟨q,rfl⟩ := hg
  change complementaryPhaseLift U A r q 0 = 0
  induction q using FreeAbelianGroup.induction_on with
  | zero => simp
  | of j =>
    rw [show complementaryPhaseLift U A r (FreeAbelianGroup.of j) 0 =
      complementaryPhaseFamily U A r j 0 from complementPhaseIndex_apply U A r j 0]
    simp [complementaryPhaseFamily,boundedPhaseFamily,hA]
  | neg q ih => simp [ih]
  | add p q hp hq => simp [hp,hq]

theorem boundedPhaseFamily_eventually_energy (j : J) :
    ∃ E₀ : ℝ, 0 ≤ E₀ ∧ ∀ᶠ n in (U : Filter ℕ),
      (∑ i, ∑ s : Fin 3, ternaryNoiseWeight s * ‖boundedPhaseFamily U A r j s n i‖^2) ≤ E₀ := by
  have hk (s : Fin 3) : (r (A j s)).val ∈ E := (r (A j s)).property
  choose M hM using hk
  refine ⟨∑ s, max (M s) 0,Finset.sum_nonneg fun _ _ => le_max_right _ _,?_⟩
  have hf : ∀ᶠ n in (U : Filter ℕ), ∀ s, scalarPhaseEnergy (boundedPhaseFamily U A r j s) n ≤ M s :=
    Filter.eventually_all.mpr hM
  filter_upwards [hf] with n hn
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro s _
  refine (le_trans ?_ (hn s)).trans (le_max_left _ _)
  unfold scalarPhaseEnergy
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_of_le_one_left (sq_nonneg _)
  fin_cases s <;> norm_num [ternaryNoiseWeight]

#print axioms complementPhaseInclusion_ker
#print axioms boundedPhaseFamily_eventually_energy
end Green17.PhaseHaar
