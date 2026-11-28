module
public import Green17.CountablePhaseSplitting
public import Green17.RawTerminalRoles
public import Green17.CharacteristicWitnessExtraction

public section
open Filter MeasureTheory
open scoped Topology BigOperators
namespace Green17.PhaseHaar
open Green17

variable {J : Type*} [Countable J] {N : ℕ → ℕ}

/-- Normalize exactly at the designated letter, only outside the eventual
set if the given phases are already anchored there. -/
@[expose] noncomputable def phaseWitnessArray
    (P : J → ∀ n, UnitPhaseWord (Fin (N n)) (Fin 3))
    (j : J) (s : Fin 3) (n : ℕ) (i : Fin (N n)) : AddCircle (1 : ℝ) :=
  if s = 0 then 0 else
    (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm ⟨(P j n).val i s,mem_sphere_zero_iff_norm.mpr ((P j n).property i s)⟩

theorem phaseWitnessArray_anchor
    (P : J → ∀ n, UnitPhaseWord (Fin (N n)) (Fin 3)) (j : J) :
    phaseWitnessArray P j 0 = 0 := by
  funext n i
  simp [phaseWitnessArray]

theorem phaseWitnessArray_eval (P : J → ∀ n, UnitPhaseWord (Fin (N n)) (Fin 3))
    (j : J) (n : ℕ) (h : ∀ i, (P j n).val i 0 = 1) (i : Fin (N n)) (s : Fin 3) :
    (AddCircle.toCircle (phaseWitnessArray P j s n i) : ℂ) = (P j n).val i s := by
  by_cases hs : s = 0
  · subst s
    simp [phaseWitnessArray,h]
  · rw [phaseWitnessArray,if_neg hs]
    let h := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
    let z : Circle := ⟨(P j n).val i s,mem_sphere_zero_iff_norm.mpr ((P j n).property i s)⟩
    have e := congrArg (fun c : Circle => (c : ℂ)) (h.apply_symm_apply z)
    change (h (h.symm z) : ℂ) = (z : ℂ) at e
    simpa only [h,AddCircle.homeomorphCircle_apply] using e

variable (U : Ultrafilter ℕ)
variable (A : J → Fin 3 → ScalarPhaseArray N)
variable (r : ScalarPhaseArray N →+ boundedPhaseSubgroup N (U : Filter ℕ))
local notation "F" => complementPhaseInclusion U A r
local notation "G" => ComplementPhaseGroup U A r
local notation "P" => ternaryPhaseSupport

@[expose] noncomputable def boundedWitnessPhase (j : J) (n : ℕ) (w : Fin (N n) → Fin 3) : ℂ :=
  ∏ i, (AddCircle.toCircle (boundedPhaseFamily U A r j (w i) n i) : ℂ)

theorem boundedWitnessPhase_norm (j : J) (n : ℕ) (w : Fin (N n) → Fin 3) :
    ‖boundedWitnessPhase U A r j n w‖ = 1 := by
  simp [boundedWitnessPhase,norm_prod,Circle.norm_coe]

@[expose] noncomputable def witnessPhaseCharacter (j : J) (p : phaseDual (⊥ : AddSubgroup G)) : ℂ :=
  (AddCircle.toCircle (p.val (complementPhaseIndex U A r j)) : ℂ)

theorem continuous_witnessPhaseCharacter (j : J) : Continuous (witnessPhaseCharacter U A r j) :=
  continuous_subtype_val.comp (continuous_evalPhase (⊥ : AddSubgroup G) _)

theorem wordPhase_role_character (j : J) (n : ℕ) (w : Fin (N n) → P) (a : Fin 3) :
    witnessPhaseCharacter U A r j (phaseRole F P a (wordPhase F P n w)) =
      ∏ i, (AddCircle.toCircle (complementaryPhaseFamily U A r j ((w i).val a) n i) : ℂ) := by
  change (AddCircle.toCircle ((wordPhase F P n w).val (roleEmbed a (complementPhaseIndex U A r j))) : ℂ) = _
  rw [wordPhase_character]
  apply Finset.prod_congr rfl
  intro i _
  have H : atomArray F P (roleEmbed a (complementPhaseIndex U A r j)) (w i) =
      F (complementPhaseIndex U A r j) ((w i).val a) := by
    unfold atomArray roleEmbed
    simp only [AddMonoidHom.coe_mk,ZeroHom.coe_mk,apply_ite (fun g => F g _),map_zero,Pi.zero_apply]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  rw [H, complementPhaseIndex_apply]

theorem wordPhase_witness_factorization (j : J) (n : ℕ) (w : Fin (N n) → P) (a : Fin 3) :
    (∏ i, (AddCircle.toCircle (A j ((w i).val a) n i) : ℂ)) =
      witnessPhaseCharacter U A r j (phaseRole F P a (wordPhase F P n w)) *
        boundedWitnessPhase U A r j n (fun i => (w i).val a) := by
  rw [wordPhase_role_character, boundedWitnessPhase, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Circle.coe_mul,← AddCircle.toCircle_add]
  congr 2
  change A j ((w i).val a) n i =
      A j ((w i).val a) n i - boundedPhaseFamily U A r j ((w i).val a) n i +
        boundedPhaseFamily U A r j ((w i).val a) n i
  exact (sub_add_cancel _ _).symm

theorem boundedWitnessPhase_anchor (hA : ∀ j, A j 0 = 0) (j : J) :
    boundedPhaseFamily U A r j 0 = 0 := by
  simp [boundedPhaseFamily,hA]

theorem complementPhase_hypotheses
    (hr : r.comp (boundedPhaseSubgroup N (U : Filter ℕ)).subtype =
      AddMonoidHom.id (boundedPhaseSubgroup N (U : Filter ℕ))) :
    (∀ a ∈ r.ker, a ∈ boundedPhaseSubgroup N (U : Filter ℕ) → a = 0) ∧
    (∀ g s, F g s ∈ r.ker) ∧ Function.Injective F := by
  exact ⟨fun _ hK hE => phase_relation_eq_zero r hr hE hK,
    complementPhaseInclusion_ker U A r hr,complementPhaseInclusion_injective U A r⟩

#print axioms wordPhase_witness_factorization
#print axioms phaseWitnessArray_eval
end Green17.PhaseHaar
