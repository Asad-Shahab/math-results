module
public import Green17.PhysicalHeadSites
public import Green17.PhysicalRawGaussianLaw

public section
open MeasureTheory ProbabilityTheory Filter WithLp Matrix
open scoped Topology
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable (N : ℕ → ℕ) (hN : ∀ i, 0 < N i)
variable (U : Ultrafilter ℕ)

@[expose] def globalPhysicalSite (r i : ℕ) : Fin (N i) :=
  if h : r < N i then ⟨r,h⟩ else ⟨0,hN i⟩

theorem globalPhysicalSite_window (hgrow : Tendsto N (U : Filter ℕ) atTop) (m : ℕ) :
    ∀ᶠ i in (U : Filter ℕ), ∀ r : Fin m,
      globalPhysicalSite N hN r.val i = physicalHeadSites N hN m i r := by
  filter_upwards [(tendsto_atTop.1 hgrow) m] with i hi
  intro r
  simp only [globalPhysicalSite,physicalHeadSites,dite_eq_left (r.isLt.trans_le hi),dite_eq_left hi]
  rfl

variable (K : ℕ → Type) [∀ m, Encodable (K m)]
variable (D : ∀ m, K m → ℕ)
variable (A : ∀ m k, GradeFamilies (fun i => Fin (N i) × Fin 2) (D m k))

abbrev GlobalPhysicalLabel := (ℕ × Fin 2) ⊕ (Σ m, K m)

@[expose] def globalPhysicalDegree : GlobalPhysicalLabel K → ℕ
  | .inl _ => 1
  | .inr ⟨m,k⟩ => D m k

@[expose] noncomputable def globalPhysicalFamily :
    ∀ j, GradeFamilies (fun i => Fin (N i) × Fin 2) (globalPhysicalDegree K D j)
  | .inl ⟨r,k⟩ => physicalRawPrimitive (fun i => Fin (N i)) (globalPhysicalSite N hN r) k
  | .inr ⟨m,k⟩ => A m k

abbrev GlobalPhysicalMarginals (ν : ProbabilityMeasure (ℕ → ℝ)) :=
  TernaryMixedRoleMarginals (fun i => Fin (N i)) U (globalPhysicalDegree K D)
    (globalPhysicalFamily N hN K D A) ν

theorem globalPhysicalDegree_pos (hD : ∀ m k, 0 < D m k) :
    ∀ j, 0 < globalPhysicalDegree K D j
  | .inl _ => Nat.one_pos
  | .inr ⟨m,k⟩ => hD m k

/-- One Gaussian process contains all raw sites and all coefficient
catalogues, in all roles. This may not be replaced by unrelated per-cutoff laws. -/
theorem exists_globalPhysicalCatalogue
    (hD : ∀ m k, 0 < D m k)
    (hA : ∀ m k, gradeClass _ U (D m k) (A m k) ∈ rolePrimitiveSpace (fun i => Fin (N i)) U (D m k)) :
    ∃ ν : ProbabilityMeasure (ℕ → ℝ), GlobalPhysicalMarginals N hN U K D A ν := by
  have hprim (j : GlobalPhysicalLabel K) :
      gradeClass _ U _ (globalPhysicalFamily N hN K D A j) ∈
        rolePrimitiveSpace (fun i => Fin (N i)) U (globalPhysicalDegree K D j) := by
    rcases j with ⟨r,k⟩ | ⟨m,k⟩
    · exact physicalRawPrimitive_primitive _ U _ k
    · exact hA m k
  obtain ⟨ν,_,hν⟩ := exists_ternaryMixedRole_model (fun i => Fin (N i)) U _ _
    (globalPhysicalDegree_pos K D hD) hprim
  exact ⟨ν,hν⟩

@[expose] def globalPhysicalGroupLabel (m : ℕ) :
    ∀ t : PhysicalHybridGroup m, physicalHybridGroupIndex (K := K m) m t → GlobalPhysicalLabel K
  | .inl r, k => .inl (r.val,k)
  | .inr _, k => .inr ⟨m,k⟩

/-- Every fixed finite raw head is jointly independent of all its physical
complement coefficients within the global law shared by all cutoffs. -/
theorem globalPhysicalCatalogue_indep (m : ℕ)
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : GlobalPhysicalMarginals N hN U K D A ν)
    (hgrow : Tendsto N (U : Filter ℕ) atTop) (hD : ∀ m k, 0 < D m k)
    (hQ : ∀ k, ∀ᶠ i in (U : Filter ℕ), gradeSiteSupported (physicalTailSites N m i) ((A m k).val i)) :
    iIndepFun (fun t (x : ℕ → ℝ)
      (j : physicalHybridGroupIndex (K := K m) m t × Fin 3) =>
      x (ternaryMixedRoleLabel (globalPhysicalGroupLabel K m t j.1) j.2)) (ν : Measure (ℕ → ℝ)) := by
  let P (t : PhysicalHybridGroup m) (i : ℕ) : Set (Fin (N i)) :=
    match t with | .inl r => {globalPhysicalSite N hN r.val i} | .inr _ => physicalTailSites N m i
  refine ternaryMixedRole_physical_groups_independent _ U _ _ ν hν
    (globalPhysicalDegree_pos K D hD) (globalPhysicalGroupLabel K m) P ?_ ?_
  · intro r t h
    filter_upwards [globalPhysicalSite_window N hN U hgrow m,
      physicalHeadSites_eventuallyDisjoint N hN U hgrow m] with i he hi
    rcases r with r | ⟨⟩ <;> rcases t with t | ⟨⟩
    · refine Set.disjoint_singleton_left.mpr ?_
      intro hz
      change globalPhysicalSite N hN r.val i ∈ ({globalPhysicalSite N hN t.val i} : Set (Fin (N i))) at hz
      exact h (congrArg Sum.inl (hi.1 (by simpa only [Set.mem_singleton_iff,he] using hz)))
    · exact Set.disjoint_singleton_left.mpr (by simpa only [he] using hi.2 r)
    · exact (Set.disjoint_singleton_left.mpr (by simpa only [he] using hi.2 t)).symm
    · exact (h rfl).elim
  · intro t k
    rcases t with r | ⟨⟩
    · change Fin 2 at k
      exact Filter.Eventually.of_forall fun i => gradeOneCoordinate_siteSupported _ k
    · exact hQ k

#print axioms exists_globalPhysicalCatalogue
#print axioms globalPhysicalCatalogue_indep
end Green17.PhaseHaar
