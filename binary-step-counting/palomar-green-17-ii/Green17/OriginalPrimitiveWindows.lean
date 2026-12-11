module
public import Green17.ProjectedTailVanishing
public import Green17.SixOrbitPrefix

public section
open Filter MeasureTheory
open scoped BigOperators InnerProductSpace
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.ReducingPrefix

variable {K : Type} [Encodable K]
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ)
variable (D : K → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))

/-- Generators list every original label in its own grade. Empty or
wrong-grade positions contribute exactly zero. -/
@[expose] noncomputable def originalWindowGenerators (d i : ℕ) :
    GradeLimit (fun i => S i × Fin 2) U d :=
  ((Function.partialInv (Encodable.encode : K → ℕ) i).elim 0 fun k =>
    if h : D k = d then gradeClass _ U d
      (transportGradeFamilies (fun i => S i × Fin 2) h (A k)) else 0)

theorem originalWindowGenerators_encode (k : K) :
    originalWindowGenerators S U D A (D k) (Encodable.encode k) = gradeClass _ U (D k) (A k) := by
  unfold originalWindowGenerators
  rw [Function.partialInv_left Encodable.encode_injective]
  simp only [Option.elim_some, dite_eq_left rfl]
  rfl

theorem originalWindowGenerators_primitive
    (hA : ∀ k, gradeClass _ U (D k) (A k) ∈ rolePrimitiveSpace S U (D k)) :
    ∀ d i, originalWindowGenerators S U D A d i ∈ rolePrimitiveSpace S U d := by
  intro d i
  unfold originalWindowGenerators
  cases he : Function.partialInv (Encodable.encode : K → ℕ) i with
  | none => exact (rolePrimitiveSpace S U d).zero_mem
  | some k =>
    dsimp only [Option.elim_some]
    split
    · rename_i h
      subst d
      exact hA k
    · exact (rolePrimitiveSpace S U d).zero_mem

@[expose] def originalWindowSizes (n d : ℕ) : ℕ := if d ≤ n then n else 0

theorem originalWindowSizes_cutoff (n d : ℕ) (h : n < d) : originalWindowSizes n d = 0 := by
  simp [originalWindowSizes, Nat.not_le.mpr h]

theorem originalWindowSizes_mono (d : ℕ) : Monotone (originalWindowSizes · d) := by
  intro n l h
  by_cases hn : d ≤ n
  · simpa [originalWindowSizes,hn,hn.trans h] using h
  · simp [originalWindowSizes,hn]

theorem originalWindow_contains (n : ℕ) (k : K) (hd : D k ≤ n) (hk : Encodable.encode k < n) :
    gradeClass _ U (D k) (A k) ∈ ternaryRolePrefix S U (D k)
      (originalWindowGenerators S U D A (D k)) (originalWindowSizes n (D k)) := by
  unfold ternaryRolePrefix originalWindowSizes
  rw [if_pos hd,← originalWindowGenerators_encode S U D A k]
  exact sixOrbitPrefix_mem_base _ _ n ⟨Encodable.encode k,hk⟩

theorem ternaryRolePrefix_mono (d : ℕ) (w : ℕ → GradeLimit (fun i => S i × Fin 2) U d) :
    Monotone (ternaryRolePrefix S U d w) := by
  intro n l h
  unfold ternaryRolePrefix sixOrbitPrefix
  apply Submodule.span_mono
  rintro _ ⟨⟨i,j⟩,rfl⟩
  exact ⟨(Fin.castLE h i,j),rfl⟩

variable (R : RoleProjectionData S U D A (originalWindowGenerators S U D A) originalWindowSizes)

theorem originalWindow_recovers_ae (hU : (U : Filter ℕ) ≤ atTop) (hD : ∀ k, 0 < D k)
    (ν : ProbabilityMeasure (ℕ → ℝ))
    (hν : RoleProjectedMarginals S U D A (originalWindowGenerators S U D A) originalWindowSizes R ν) :
    ∀ᵐ x ∂(ν : Measure (ℕ → ℝ)), ∀ (n : ℕ) (k : K) (j : Fin 3), D k ≤ n → Encodable.encode k < n →
      x (ternaryMixedRoleLabel (RoleProjectedLabel.base S U D A _ _ R k) j) =
        ∑ l, R.coeff n k l * x (ternaryMixedRoleLabel
          (RoleProjectedLabel.head S U D A _ _ R n ⟨⟨D k,hD k⟩,l⟩) j) := by
  have hzero (n : ℕ) (k : K) (j : Fin 3) : ∀ᵐ x ∂(ν : Measure (ℕ → ℝ)),
      D k ≤ n → Encodable.encode k < n →
      x (ternaryMixedRoleLabel (RoleProjectedLabel.pend S U D A _ _ R n k) j) = 0 := by
    by_cases h : D k ≤ n ∧ Encodable.encode k < n
    · filter_upwards [RoleProjectedCatalogue_pend_zero_ae S U D A _ _ R hU ν hν n k j
        (originalWindow_contains S U D A n k h.1 h.2)] with x hx
      exact fun _ _ => hx
    · exact Filter.Eventually.of_forall fun _ a b => (h ⟨a,b⟩).elim
  have hzero' : ∀ᵐ x ∂(ν : Measure (ℕ → ℝ)), ∀ n k j, D k ≤ n → Encodable.encode k < n →
      x (ternaryMixedRoleLabel (RoleProjectedLabel.pend S U D A _ _ R n k) j) = 0 := by
    simp only [ae_all_iff]
    exact fun n k j a b => (hzero n k j).mono (fun _ hx => hx a b)
  filter_upwards [RoleProjectedCatalogue_split_ae S U hU D A _ _ R hD ν hν,hzero'] with x hx hz
  intro n k j a b
  simpa only [hz n k j a b,add_zero] using hx n k j

#print axioms originalWindow_recovers_ae
end Green17.PhaseHaar
