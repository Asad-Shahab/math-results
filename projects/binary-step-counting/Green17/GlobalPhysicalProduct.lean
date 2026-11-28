module
public import Green17.GlobalPhysicalCatalogue
public import Green17.FiniteGroupProductLaw
public import Mathlib.Probability.Independence.InfinitePi

public section
open Filter MeasureTheory ProbabilityTheory Matrix WithLp
open scoped Topology
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.PrefixHitting

variable (N : ℕ → ℕ) (hN : ∀ i, 0 < N i) (U : Ultrafilter ℕ)
variable (K : ℕ → Type) [∀ m, Encodable (K m)]
variable (D : ∀ m, K m → ℕ)
variable (A : ∀ m k, GradeFamilies (fun i => Fin (N i) × Fin 2) (D m k))
local notation "S" => (fun i => Fin (N i))
local notation "G" => (globalPhysicalDegree K D)
local notation "B" => (globalPhysicalFamily N hN K D A)

@[expose] noncomputable def globalRawRead (r : ℕ) (x : ℕ → ℝ) :
    EuclideanSpace ℝ (Fin 2 × Fin 3) :=
  toLp 2 (fun j => x (ternaryMixedRoleLabel (Sum.inl (r,j.1) : GlobalPhysicalLabel K) j.2))

@[expose] def globalCoefficientRead (m : ℕ) (x : ℕ → ℝ) (j : K m × Fin 3) :=
  x (ternaryMixedRoleLabel (Sum.inr ⟨m,j.1⟩ : GlobalPhysicalLabel K) j.2)

theorem measurable_globalRawRead (r : ℕ) : Measurable (globalRawRead K r) :=
  ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_apply _)).measurable

theorem measurable_globalCoefficientRead (m : ℕ) : Measurable (globalCoefficientRead K m) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

@[expose] noncomputable def gaussianRawObservationLaw : Measure (EuclideanSpace ℝ (Fin 2 × Fin 3)) :=
  (stdGaussian (EuclideanSpace ℝ ternaryPhaseSupport)).map
    (Green17.matrixEuclideanMap rawGaussianObservationMatrix)

theorem globalPhysical_rawLaw (ν : ProbabilityMeasure (ℕ → ℝ))
    (hν : GlobalPhysicalMarginals N hN U K D A ν) (r : ℕ) :
    (ν : Measure (ℕ → ℝ)).map (globalRawRead K r) = gaussianRawObservationLaw := by
  let f (j : Fin 2 × Fin 3) :=
    ternaryMixedRoleLabel (Sum.inl (r,j.1) : GlobalPhysicalLabel K) j.2
  change (ν.map (fun x => toLp 2 (fun j => x (f j))) : Measure (EuclideanSpace ℝ (Fin 2 × Fin 3))) = _
  rw [hν (Fin 2 × Fin 3) f,gaussianRawObservationLaw,matrixEuclideanMap_stdGaussian_gram]
  congr 1
  ext j l
  change primitiveListCovariance _ U (ternaryMixedRoleDegree G) (ternaryMixedRoleCatalogue S G B)
    (f j) (f l) = _
  unfold f
  rw [ternaryMixedRole_covariance_label S U _ _]
  change primitivePairCovariance _ U
    (ternaryRoleImage S j.2 (physicalRawPrimitive S (globalPhysicalSite N hN r) j.1))
    (ternaryRoleImage S l.2 (physicalRawPrimitive S (globalPhysicalSite N hN r) l.1)) = _
  rw [physicalRawPrimitive_covariance S U _ _ _ _ _ _ true (Filter.Eventually.of_forall fun _ => by simp)]
  simp [rawGaussianObservationMatrix,Matrix.mul_apply]

/-- Finite mixed laws are all projections of the same process; this gives
their native product distributions without choosing new copies for each m. -/
theorem globalPhysical_fixedHeadLaw (ν : ProbabilityMeasure (ℕ → ℝ))
    (hν : GlobalPhysicalMarginals N hN U K D A ν)
    (hgrow : Tendsto N (U : Filter ℕ) atTop) (hD : ∀ m k, 0 < D m k) (m : ℕ)
    (hQ : ∀ k, ∀ᶠ i in (U : Filter ℕ), gradeSiteSupported (physicalTailSites N m i) ((A m k).val i)) :
    (ν : Measure (ℕ → ℝ)).map
      (fun x => ((fun r : Fin m => globalRawRead K r.val x),globalCoefficientRead K m x)) =
      (Measure.pi (fun _ : Fin m => gaussianRawObservationLaw)).prod
        ((ν : Measure (ℕ → ℝ)).map (globalCoefficientRead K m)) := by
  let X (r : Fin m) := globalRawRead K r.val
  let Y := globalCoefficientRead K m
  let Gp (i : PhysicalHybridGroup m) := physicalHybridGroupIndex (K := K m) m i × Fin 3 → ℝ
  let H (i : PhysicalHybridGroup m) := FiniteGroupType (EuclideanSpace ℝ (Fin 2 × Fin 3)) (K m × Fin 3 → ℝ) i
  let read (i : PhysicalHybridGroup m) (x : ℕ → ℝ)
      (j : physicalHybridGroupIndex (K := K m) m i × Fin 3) :=
    x (ternaryMixedRoleLabel (globalPhysicalGroupLabel K m i j.1) j.2)
  let q : ∀ i : PhysicalHybridGroup m, Gp i → H i := fun i => match i with
    | .inl _ => toLp 2
    | .inr _ => id
  have hq (i : PhysicalHybridGroup m) : Measurable (q i) := by
    rcases i with _ | _
    · change Measurable (toLp 2 : (Fin 2 × Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 2 × Fin 3))
      exact (PiLp.continuous_toLp 2 _).measurable
    · exact measurable_id
  have hind := globalPhysicalCatalogue_indep N hN U K D A m ν hν hgrow hD hQ
  have hi : iIndepFun (finiteGroupRead X Y) (ν : Measure (ℕ → ℝ)) := by
    have hc := hind.comp q hq
    have he : (fun i => q i ∘ read i) = finiteGroupRead X Y := by
      funext i
      rcases i with _ | _ <;> rfl
    rw [← he]
    exact hc
  have h := finiteGroup_productLaw (ν : Measure (ℕ → ℝ)) X Y
    (fun r => measurable_globalRawRead K r.val) (measurable_globalCoefficientRead K m) hi
  change (ν : Measure (ℕ → ℝ)).map (fun x => ((fun r => X r x),Y x)) = _
  rw [h]
  congr 1
  exact congrArg Measure.pi (funext (fun r : Fin m => globalPhysical_rawLaw N hN U K D A ν hν r.val))

/-- All raw Gaussian observation blocks in the common catalogue have
their independent infinite product law. -/
theorem globalPhysical_allRawLaw (ν : ProbabilityMeasure (ℕ → ℝ))
    (hν : GlobalPhysicalMarginals N hN U K D A ν)
    (hgrow : Tendsto N (U : Filter ℕ) atTop) (hD : ∀ m k, 0 < D m k) :
    (ν : Measure (ℕ → ℝ)).map (fun x r => globalRawRead K r x) =
      Measure.infinitePi (fun _ : ℕ => gaussianRawObservationLaw) := by
  have hd (r t : ℕ) (h : r ≠ t) : ∀ᶠ i in (U : Filter ℕ),
      Disjoint ({globalPhysicalSite N hN r i} : Set (Fin (N i))) {globalPhysicalSite N hN t i} := by
    filter_upwards [(tendsto_atTop.1 hgrow) (max r t + 1)] with i hi
    have hr : r < N i := (Nat.lt_succ_of_le (Nat.le_max_left _ _)).trans_le hi
    have ht : t < N i := (Nat.lt_succ_of_le (Nat.le_max_right _ _)).trans_le hi
    refine Set.disjoint_singleton_left.mpr ?_
    intro hh
    have he := congrArg Fin.val (Set.mem_singleton_iff.mp hh)
    exact h (by simpa only [globalPhysicalSite,dite_eq_left hr,dite_eq_left ht] using he)
  have hI := ternaryMixedRole_physical_groups_independent S U G B ν hν
    (globalPhysicalDegree_pos K D hD) (fun (r : ℕ) (k : Fin 2) => Sum.inl (r,k))
    (fun r i => {globalPhysicalSite N hN r i}) hd
      (fun r k => Filter.Eventually.of_forall fun i => gradeOneCoordinate_siteSupported _ k)
  let f (_ : ℕ) : (Fin 2 × Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 2 × Fin 3) := toLp 2
  have hI' : iIndepFun (globalRawRead K) (ν : Measure (ℕ → ℝ)) :=
    hI.comp f (fun _ => (PiLp.continuous_toLp 2 _).measurable)
  rw [hI'.map_fun_eq_infinitePi_map (measurable_globalRawRead K)]
  congr 1
  exact funext (globalPhysical_rawLaw N hN U K D A ν hν)

#print axioms globalPhysical_allRawLaw
#print axioms globalPhysical_rawLaw
#print axioms globalPhysical_fixedHeadLaw
end Green17.PhaseHaar
