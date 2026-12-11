module
public import Green17.PhysicalHybridCatalogue

public section
open Filter
namespace Green17.PhaseHaar

@[expose] def physicalHeadSites (N : ℕ → ℕ) (hN : ∀ i, 0 < N i) (m : ℕ)
    (i : ℕ) (j : Fin m) : Fin (N i) :=
  if h : m ≤ N i then Fin.castLE h j else ⟨0,hN i⟩

@[expose] def physicalTailSites (N : ℕ → ℕ) (m i : ℕ) : Set (Fin (N i)) :=
  {a | m ≤ a.val}

/-- Fixed windows genuinely exist in the growing physical experiments; the
arbitrary values for early small dimensions disappear in the ultralimit. -/
theorem physicalHeadSites_eventuallyDisjoint (N : ℕ → ℕ) (hN : ∀ i, 0 < N i)
    (U : Ultrafilter ℕ) (hgrow : Tendsto N (U : Filter ℕ) atTop) (m : ℕ) :
    ∀ᶠ i in (U : Filter ℕ), Function.Injective (physicalHeadSites N hN m i) ∧
      ∀ a, physicalHeadSites N hN m i a ∉ physicalTailSites N m i := by
  filter_upwards [(tendsto_atTop.1 hgrow) m] with i hi
  constructor
  · intro a b h
    have he : Fin.castLE hi a = Fin.castLE hi b := by simpa only [physicalHeadSites,dite_eq_left hi] using h
    exact Fin.castLE_injective _ he
  · intro a
    simp only [physicalHeadSites,dite_eq_left hi,physicalTailSites,Set.mem_setOf_eq,Fin.val_castLE]
    exact Nat.not_le_of_lt a.isLt

#print axioms physicalHeadSites_eventuallyDisjoint
end Green17.PhaseHaar
