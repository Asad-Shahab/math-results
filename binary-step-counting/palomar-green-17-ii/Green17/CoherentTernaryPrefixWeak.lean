module
public import Green17.GlobalGaussianPrefixCoherence
public import Green17.PhysicalPrefixExpectation

public section
open MeasureTheory Filter WithLp
open scoped Topology BigOperators BoundedContinuousFunction
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct

@[expose] def globalComplementOnlyCode : ℕ ↪ ℕ :=
  ⟨fun n => 2*n,fun a b h => by change 2*a = 2*b at h; omega⟩

theorem globalJointTestDecode_complementOnly (n : ℕ) :
    globalJointTestDecode (globalComplementOnlyCode n) = .inl (physicalPrefixPhaseIndex n) := by
  change (Encodable.decodeSum (2*n)).getD _ = _
  rw [Encodable.decodeSum]
  have h : Nat.bodd (2*n) = false := by rw [Nat.mul_comm]; simp [Nat.bodd]
  rw [h,Nat.div2_val]
  have h' : 2*n/2 = n := by omega
  rw [h']
  unfold physicalPrefixPhaseIndex
  change ((Encodable.decode (α := ℕ × ℕ × Fin 3) n).map
    (Sum.inl : ℕ × ℕ × Fin 3 → GlobalJointTest)).getD (.inl (0,0,0)) = _
  cases (Encodable.decode (α := ℕ × ℕ × Fin 3) n) <;> rfl

variable (N : ℕ → ℕ) (hN : ∀ i, 0 < N i)
variable (c : ℕ → ∀ i, (Fin (N i) → Fin 3) → ℝ) (d : ℕ → ℕ)

set_option maxHeartbeats 1200000 in
/-- The true ternary-prefix limit uses exactly the same coefficients as
the coherent Gaussian-filled prefix identity. -/
theorem coherentTernaryPrefixWeak
    (U : Ultrafilter ℕ) (hGrow : Tendsto N (U : Filter ℕ) atTop)
    (hd : ∀ r i w, d r < siteModeDegree w → c r i w = 0)
    (R : ℕ → ℝ) (hR0 : ∀ r, 0 ≤ R r)
    (hR : ∀ r i, (∑ w, (c r i w)^2) ≤ (R r)^2)
    (ν : ProbabilityMeasure (ℕ → ℝ)) (Z : ℕ → ((ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ))
    (hW : ∀ (s : Finset ℕ) (γ : ℕ → ℝ) (t : ℝ),
        Tendsto (fun i => ∫ x, smoothPhase t ((∑ r ∈ s, γ r • prefixCoherencePhysical N hN c d r i) x)
          ∂std (FullAtomSpace N i)) (U : Filter ℕ)
          (𝓝 (∫ x, smoothPhase t ((∑ r ∈ s, γ r • Z r) x) ∂(ν : Measure (ℕ → ℝ)))))
    (m : ℕ) (s : Finset (ℕ × Fin 3)) (β : s → ℝ) (t : ℝ) :
    let e : (s × (Fin m → Fin 3)) ↪ ℕ := physicalPrefixSelect (Function.Embedding.subtype (· ∈ s))
    let μ := Measure.pi (fun _ : Fin m => (ternaryPhaseProbability : Measure ternaryPhaseSupport))
    let role (j : s) := j.val.2
    Tendsto (fun i => ∫ x, smoothPhase t (∑ j : s, β j * jointHybridPolynomial
      (physicalPrefixMask N m) (role j) (c j.val.1 i) x) ∂jointHybridLaw (physicalPrefixMask N m))
      (U : Filter ℕ) (𝓝 (∫ a, ∫ x, physicalPrefixWeakTest role β t a
        (lpVectorRead (ν : Measure (ℕ → ℝ)) (fun j => Z (globalComplementOnlyCode (e j))) x)
          ∂(ν : Measure (ℕ → ℝ)) ∂μ)) := by
  classical
  let b (r : ℕ) := (Nat.unpair r).1
  let X := physicalComplementSliceL2 N (c ∘ b) physicalPrefixCoeffHead (d ∘ b)
  let p := physicalPrefixPhaseIndex
  let a := globalComplementOnlyCode
  let Z' (n : ℕ) := Z (a n)
  let e : (s × (Fin m → Fin 3)) ↪ ℕ := physicalPrefixSelect (Function.Embedding.subtype (· ∈ s))
  have hf (r i : ℕ) : prefixCoherencePhysical N hN c d (a r) i =
      complementPhysicalRole N X (p r).1 (p r).2.1 (p r).2.2 i := by
    unfold prefixCoherencePhysical
    rw [globalJointTestDecode_complementOnly]
    rfl
  have hC (S : Finset ℕ) (γ : ℕ → ℝ) :=
    hW (S.map a) (Function.extend a γ 0) 1
  have he (γ : ℕ → ℝ) (r : ℕ) : Function.extend a γ 0 (a r) = γ r :=
    a.injective.extend_apply _ _ _
  have hT (S : Finset ℕ) (γ : ℕ → ℝ) :
      Tendsto (fun i => ∫ x, smoothPhase 1 ((∑ r ∈ S, γ r •
        complementPhysicalRole N X (p r).1 (p r).2.1 (p r).2.2 i) x) ∂std (FullAtomSpace N i)) (U : Filter ℕ)
        (𝓝 (∫ x, smoothPhase 1 ((∑ r ∈ S, γ r • Z' r) x) ∂(ν : Measure (ℕ → ℝ)))) := by
    simpa only [Finset.sum_map,he,hf,Z'] using hC S γ
  have h := physicalPrefix_integral_tendsto N (c ∘ b) physicalPrefixCoeffHead (d ∘ b) U
    ((tendsto_atTop.1 hGrow) m) (fun r i w => hd (b r) i w) (R ∘ b) (fun r => hR0 (b r))
    (fun r i => hR (b r) i) p ν Z' hT
    e (fun j h => physicalPrefixCoeffIndex j.val.1 h)
    (fun j : s => physicalPrefixCoeffIndex j.val.1 (fun _ : Fin m => 0)) (fun j => j.val.2) β t
    (fun j h => physicalPrefixSelect_decode (Function.Embedding.subtype (· ∈ s)) j h)
    (fun _ _ _ => by simp only [Function.comp_apply,b,physicalPrefixCoeffIndex_base])
    (fun j h => physicalPrefixCoeffIndex_head j.val.1 h)
  apply h.congr'
  filter_upwards [(tendsto_atTop.1 hGrow) m] with i hi
  simpa only [Function.comp_apply,b,physicalPrefixCoeffIndex_base] using
    (physicalPrefixExpectation_eq N hi (fun j : s => c j.val.1 i) (fun j : s => j.val.2) β t).symm

#print axioms coherentTernaryPrefixWeak
end Green17.PhaseHaar
