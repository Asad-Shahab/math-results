module
public import Green17.PhaseHaarLaw
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The Haar model of the exact ternary resonance subgroup has identical Haar
marginals and is unchanged by an independent common diagonal phase draw. -/
public section
open MeasureTheory
open scoped BigOperators
namespace Green17.PhaseHaar

variable {G S B : Type*} [AddCommGroup G] [AddCommGroup B]

/-- The exact resonance condition for every point of the local support. -/
@[expose] def phaseResonance (F : G →+ (S → B)) (D : Set (Fin 3 → S)) :
    AddSubgroup (Fin 3 → G) :=
  (show (Fin 3 → G) →+ (D → B) from
    { toFun := fun a d => ∑ j, F (a j) (d.val j)
      map_zero' := by ext d; simp
      map_add' := by intro a b; ext d; simp [Finset.sum_add_distrib] }).ker

@[expose] def roleEmbed (j : Fin 3) : G →+ (Fin 3 → G) where
  toFun g k := if j = k then g else 0
  map_zero' := by funext k; simp
  map_add' g h := by funext k; by_cases h : j = k <;> simp [h]

@[expose] def phaseSum : (Fin 3 → G) →+ G where
  toFun a := ∑ j, a j
  map_zero' := by simp
  map_add' := by intro a b; simp [Finset.sum_add_distrib]

@[simp] theorem phaseSum_roleEmbed (j : Fin 3) (g : G) :
    phaseSum (roleEmbed j g) = g := by
  change (∑ k : Fin 3, if j = k then g else 0) = g
  simp

theorem resonance_sum_zero (F : G →+ (S → B)) (hF : Function.Injective F)
    (D : Set (Fin 3 → S)) (hD : ∀ s, (fun _ => s) ∈ D)
    (a : Fin 3 → G) (ha : a ∈ phaseResonance F D) : phaseSum a = 0 := by
  apply hF
  funext x
  have hz : (fun d : D => ∑ j, F (a j) (d.val j)) = 0 := ha
  have hx := congrFun hz ⟨fun _ => x,hD x⟩
  change (∑ j, F (a j) x) = 0 at hx
  change F (∑ j, a j) x = F 0 x
  rw [map_sum,map_zero]
  exact hx

theorem roleEmbed_mem_resonance_iff (F : G →+ (S → B)) (hF : Function.Injective F)
    (D : Set (Fin 3 → S)) (hD : ∀ s, (fun _ => s) ∈ D)
    (j : Fin 3) (g : G) : roleEmbed j g ∈ phaseResonance F D ↔ g = 0 := by
  constructor
  · intro h
    simpa using resonance_sum_zero F hF D hD _ h
  · rintro rfl
    rw [map_zero]
    exact (phaseResonance F D).zero_mem

variable [Countable G]

/-- The (j)-th coordinate of the joint phase state, on the full dual. -/
@[expose] noncomputable def phaseRole (F : G →+ (S → B)) (D : Set (Fin 3 → S)) (j : Fin 3) :
    phaseDual (phaseResonance F D) →+ phaseDual (⊥ : AddSubgroup G) :=
  pullbackPhase (⊥ : AddSubgroup G) (phaseResonance F D) (roleEmbed j) <| by
    intro r hr
    have : r = 0 := hr
    rw [this,map_zero]
    exact (phaseResonance F D).zero_mem

theorem map_phaseRole_haar (F : G →+ (S → B)) (hF : Function.Injective F)
    (D : Set (Fin 3 → S)) (hD : ∀ s, (fun _ => s) ∈ D) (j : Fin 3) :
    (phaseHaar (phaseResonance F D)).map (phaseRole F D j) = phaseHaar (⊥ : AddSubgroup G) := by
  apply map_pullbackPhase_haar
  exact roleEmbed_mem_resonance_iff F hF D hD j

/-- Diagonal phase state induced by sum of the three character indices. -/
@[expose] noncomputable def phaseDiagonal (F : G →+ (S → B)) (hF : Function.Injective F)
    (D : Set (Fin 3 → S)) (hD : ∀ s, (fun _ => s) ∈ D) :
    phaseDual (⊥ : AddSubgroup G) →+ phaseDual (phaseResonance F D) :=
  pullbackPhase (phaseResonance F D) ⊥ phaseSum fun r hr => resonance_sum_zero F hF D hD r hr

omit [Countable G] in
theorem phaseRole_diagonal (F : G →+ (S → B)) (hF : Function.Injective F)
    (D : Set (Fin 3 → S)) (hD : ∀ s, (fun _ => s) ∈ D) (j : Fin 3)
    (p : phaseDual (⊥ : AddSubgroup G)) :
    phaseRole F D j (phaseDiagonal F hF D hD p) = p := by
  apply Subtype.ext
  funext g
  change p.val (phaseSum (roleEmbed j g)) = p.val g
  rw [phaseSum_roleEmbed]

theorem map_phase_common_add (F : G →+ (S → B)) (hF : Function.Injective F)
    (D : Set (Fin 3 → S)) (hD : ∀ s, (fun _ => s) ∈ D) :
    ((phaseHaar (⊥ : AddSubgroup G)).prod (phaseHaar (phaseResonance F D))).map
      (fun q => phaseDiagonal F hF D hD q.1 + q.2) = phaseHaar (phaseResonance F D) := by
  apply PrefixHitting.map_add_prod_leftInvariant
  apply Continuous.measurable
  exact continuous_pullbackPhase _ _ _ _

#print axioms map_phaseRole_haar
#print axioms phaseRole_diagonal
#print axioms map_phase_common_add
end Green17.PhaseHaar
