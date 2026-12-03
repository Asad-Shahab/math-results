module
public import Green17.ChooseResidualTerminalData
public import Green17.TerminalCompleteHitting

public section
open Filter
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

theorem residualCatalogue_positiveDegrees (d : ℕ → ℕ → ℕ) (hd : ∀ m k, 0 < d m k) :
    ∀ k : GlobalResidualLabel,
      0 < physicalResidualDegree (J := ℕ) (complementResidualDegree d) k := by
  rintro (⟨r,b⟩ | (⟨m,k⟩ | ⟨⟩) | (⟨m,k⟩ | ⟨⟩)) <;> first | exact Nat.one_pos | exact hd _ _

theorem residualCatalogue_primitive
    (N : ℕ → ℕ) (hN : ∀ i, 0 < N i) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (d : ℕ → ℕ → ℕ) (A : ∀ m k, GradeFamilies (FullRoleSpace N) (d m k))
    (hA : ∀ m k, gradeClass _ U _ (A m k) ∈ rolePrimitiveSpace (fun i => Fin (N i)) U (d m k))
    (k : GlobalResidualLabel) :
    gradeClass _ U _ (physicalResidualCatalogue (fun i => Fin (N i)) U hU
      (globalPhysicalSite N hN) (complementResidualDegree d) (complementResidualFamily N d A) k) ∈
      rolePrimitiveSpace (fun i => Fin (N i)) U (physicalResidualDegree (J := ℕ) (complementResidualDegree d) k) := by
  rcases k with (⟨r,b⟩ | (⟨m,t⟩ | ⟨⟩) | (⟨m,t⟩ | ⟨⟩))
  · exact physicalRawPrimitive_primitive _ U _ b
  · exact hA m t
  · exact degree_one_is_primitive _ U _
  · exact physicalResidualFamily_primitive _ U hU _ _ (hA m t)
  · exact degree_one_is_primitive _ U _

#print axioms residualCatalogue_primitive
end Green17.PhaseHaar
