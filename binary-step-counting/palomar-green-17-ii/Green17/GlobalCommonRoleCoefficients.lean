module
public import Green17.GlobalComplementRawApproximants
public import Green17.SharedRoleFromRead
public import Green17.TernaryRoleSameMarginal

public section
open Filter MeasureTheory Matrix
open scoped Topology
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

abbrev WholeRoleKey := GlobalPhysicalLabel (fun _ => ℕ)
@[expose] noncomputable def wholeRoleKeyAt (n : ℕ) : WholeRoleKey :=
  (Function.partialInv (Encodable.encode : WholeRoleKey → ℕ) n).getD (.inl (0,0))

theorem wholeRoleKeyAt_encode (k : WholeRoleKey) : wholeRoleKeyAt (Encodable.encode k) = k := by
  rw [wholeRoleKeyAt,Function.partialInv_left Encodable.encode_injective]
  rfl

@[expose] noncomputable def wholeRoleRead (j : Fin 3) : (ℕ → ℝ) → ℕ → ℝ :=
  coordinateRelabel (fun n => ternaryMixedRoleLabel (wholeRoleKeyAt n) j)

variable (N : ℕ → ℕ) (hN : ∀ i, 0 < N i)
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
variable (F : ∀ m, ℕ → PrimitiveFiniteForm U (LocalComplementSpace N m))
local notation "S" => (fun i => Fin (N i))
local notation "D" => (globalPhysicalDegree (fun _ : ℕ => ℕ) (fun m =>
  catalogueDegrees U (FullRoleSpace N) (fun a => physicalPadForm N U m (F m a))))
local notation "B" => (globalPhysicalFamily N hN (fun _ : ℕ => ℕ) (fun m =>
  catalogueDegrees U (FullRoleSpace N) (fun a => physicalPadForm N U m (F m a))) (fun m =>
  catalogueFamilies U (FullRoleSpace N) (fun a => physicalPadForm N U m (F m a))))
local notation "E" => (ternaryMixedRoleDegree D)
local notation "C" => (ternaryMixedRoleCatalogue S D B)

include hU in
theorem wholeRoleRead_preserving
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : TernaryMixedRoleMarginals S U D B ν) (j : Fin 3) :
    MeasurePreserving (wholeRoleRead j) (ν : Measure (ℕ → ℝ))
      ((ν : Measure (ℕ → ℝ)).map (wholeRoleRead 0)) := by
  refine ⟨measurable_coordinateRelabel _,?_⟩
  exact congrArg ProbabilityMeasure.toMeasure
    (ternaryMixedRole_sameMarginal S U hU D B ν hν wholeRoleKeyAt j 0)

include hU in
set_option maxHeartbeats 1000000 in
/-- The three role copies of each coherent tail coefficient are realizations
of one common measurable function, not independent a.e. version choices. -/
theorem exists_commonRole_coefficient
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : TernaryMixedRoleMarginals S U D B ν)
    (m r : ℕ)
    (v : Fin 3 → ℕ → ((ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ))
    (z : Fin 3 → ((ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ))
    (hv : ∀ j a, (v j a : (ℕ → ℝ) → ℝ) =ᵐ[(ν : Measure (ℕ → ℝ))]
      (globalComplementExpression N U F m (Nat.pair r a) j).eval (FullAtomSpace N) U E C)
    (hz : ∀ j, Tendsto (v j) atTop (𝓝 (z j))) :
    ∃ p : (ℕ → ℝ) →₂[((ν : Measure (ℕ → ℝ)).map (wholeRoleRead 0))] ℝ,
      ∀ j, z j = Lp.compMeasurePreserving (wholeRoleRead j)
        (wholeRoleRead_preserving N hN U hU F ν hν j) p := by
  let form (a : ℕ) := F m (Nat.pair r a)
  let key (a : ℕ) (k : (form a).J) : WholeRoleKey :=
    .inr ⟨m,(catalogueExpression U (FullRoleSpace N)
      (fun u => physicalPadForm N U m (F m u)) (Nat.pair r a)).idx k⟩
  let gram (a : ℕ) (f g : (form a).J) :=
    primitivePairCovariance _ U (B (key a f)) (B (key a g))
  let φ (a : ℕ) (y : ℕ → ℝ) := wickLinearEval (gram a)
    (fun k => y (Encodable.encode (key a k))) (form a).terms
  have hφ (a : ℕ) : Measurable (φ a) :=
    (continuous_wickLinearEval_comp _ _ (fun _ => continuous_apply _) _).measurable
  apply exists_role_L2_of_common_formulas _ _ 0 wholeRoleRead
    (wholeRoleRead_preserving N hN U hU F ν hν) φ hφ v z ?_ hz
  intro j a
  apply (hv j a).trans
  apply Eventually.of_forall
  intro x
  let idx (k : (form a).J) := ternaryMixedRoleLabel (key a k) j
  have hc : primitiveListCovariance (FullAtomSpace N) U (E ∘ idx) (fun k => C (idx k)) = gram a := by
    funext f g
    exact ternaryMixedRole_sameRoleCovariance S U hU D B (key a f) (key a g) j
  change wickLinearEval (primitiveListCovariance (FullAtomSpace N) U (E ∘ idx) (fun k => C (idx k)))
    (fun k => x (idx k)) (form a).terms = _
  rw [hc]
  unfold φ wholeRoleRead coordinateRelabel
  simp only [Function.comp_apply,wholeRoleKeyAt_encode,idx]

#print axioms exists_commonRole_coefficient
end Green17.PhaseHaar
