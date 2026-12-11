module
public import Green17.PhysicalRawPrimitives
public import Green17.PhysicalCoordinateGroups
public import Green17.PhysicalComplementEmbedding

public section
open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable {K : Type} [Encodable K] (m : ℕ)
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (s : ∀ i, Fin m → S i)
variable (D : K → ℕ)
variable (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))

abbrev PhysicalHybridLabel := (Fin m × Fin 2) ⊕ K

@[expose] def physicalHybridDegree : PhysicalHybridLabel (K := K) m → ℕ
  | .inl _ => 1
  | .inr a => D a

@[expose] noncomputable def physicalHybridFamily :
    ∀ k, GradeFamilies (fun i => S i × Fin 2) (physicalHybridDegree m D k)
  | .inl ⟨a,b⟩ => physicalRawPrimitive S (fun i => s i a) b
  | .inr a => A a

abbrev PhysicalHybridMarginals (ν : ProbabilityMeasure (ℕ → ℝ)) :=
  TernaryMixedRoleMarginals S U (physicalHybridDegree m D) (physicalHybridFamily m S s D A) ν

theorem exists_physicalHybridCatalogue (hD : ∀ k, 0 < D k)
    (hA : ∀ k, gradeClass _ U (D k) (A k) ∈ rolePrimitiveSpace S U (D k)) :
    ∃ ν : ProbabilityMeasure (ℕ → ℝ), PhysicalHybridMarginals m S U s D A ν := by
  have hp (a : PhysicalHybridLabel (K := K) m) : 0 < physicalHybridDegree m D a := by
    cases a with
    | inl => exact Nat.one_pos
    | inr k => exact hD k
  have ha (a : PhysicalHybridLabel (K := K) m) :
      gradeClass _ U _ (physicalHybridFamily m S s D A a) ∈
        rolePrimitiveSpace S U (physicalHybridDegree m D a) := by
    rcases a with ⟨a,b⟩ | k
    · exact physicalRawPrimitive_primitive S U (fun i => s i a) b
    · exact hA k
  obtain ⟨ν,_,hν⟩ := exists_ternaryMixedRole_model S U _ _ hp ha
  exact ⟨ν,hν⟩

abbrev PhysicalHybridGroup := Fin m ⊕ Unit

@[expose] def physicalHybridGroupIndex : PhysicalHybridGroup m → Type
  | .inl _ => Fin 2
  | .inr _ => K

@[expose] def physicalHybridGroupLabel : ∀ a : PhysicalHybridGroup m, physicalHybridGroupIndex (K := K) m a →
    PhysicalHybridLabel (K := K) m
  | .inl a, b => .inl (a,b)
  | .inr _, k => .inr k

/-- Finite raw Gaussian blocks and their whole coefficient catalogue are
independent as complete three-role processes on the same law. -/
theorem physicalHybridCatalogue_independent (ν : ProbabilityMeasure (ℕ → ℝ))
    (hν : PhysicalHybridMarginals m S U s D A ν) (hD : ∀ k, 0 < D k)
    (Q : ∀ i, Set (S i))
    (hs : ∀ᶠ i in (U : Filter ℕ), Function.Injective (s i) ∧ ∀ a, s i a ∉ Q i)
    (hQ : ∀ k, ∀ᶠ i in (U : Filter ℕ), gradeSiteSupported (Q i) ((A k).val i)) :
    iIndepFun (fun t (x : ℕ → ℝ) (j : physicalHybridGroupIndex (K := K) m t × Fin 3) =>
      x (ternaryMixedRoleLabel (physicalHybridGroupLabel m t j.1) j.2)) (ν : Measure (ℕ → ℝ)) := by
  let P (t : PhysicalHybridGroup m) (i : ℕ) : Set (S i) :=
    match t with | .inl a => {s i a} | .inr _ => Q i
  refine ternaryMixedRole_physical_groups_independent S U _ _ ν hν ?_ (physicalHybridGroupLabel m) P ?_ ?_
  · rintro (⟨a,b⟩ | k)
    · exact Nat.one_pos
    · exact hD k
  · intro t u htu
    filter_upwards [hs] with i hi
    rcases t with t | ⟨⟩ <;> rcases u with u | ⟨⟩
    · refine Set.disjoint_singleton_left.mpr ?_
      intro he
      exact htu (congrArg Sum.inl (hi.1 he))
    · exact Set.disjoint_singleton_left.mpr (hi.2 t)
    · exact (Set.disjoint_singleton_left.mpr (hi.2 u)).symm
    · exact (htu rfl).elim
  · intro t a
    rcases t with t | ⟨⟩
    · change Fin 2 at a
      exact Filter.Eventually.of_forall fun i => gradeOneCoordinate_siteSupported (s i t) a
    · exact hQ a

#print axioms exists_physicalHybridCatalogue
#print axioms physicalHybridCatalogue_independent
end Green17.PhaseHaar
