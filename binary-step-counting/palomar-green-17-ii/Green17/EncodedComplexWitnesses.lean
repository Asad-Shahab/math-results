module
public import Green17.ComplexWitnessRealization

public section
open MeasureTheory Filter
open scoped Topology BigOperators
namespace Green17.PhaseHaar
open Green17 SymmetricChaos CharacteristicRefinement

variable {J : Type*} [Encodable J] {N : ℕ → ℕ}

@[expose] noncomputable def encodedComplexWitnessCoefficients
    (V : J → ∀ i, TWord (N i) → ℂ) (a i : ℕ) (k : TWord (N i)) : ℝ :=
  ((Encodable.decode (α := J × Bool) a).elim 0
    (fun j => ternaryWordCoeff (complexWitnessRealPart (V j.1 i) j.2) k))

@[expose] def encodedComplexWitnessDegrees (d : J → ℕ) (a : ℕ) : ℕ :=
  (Encodable.decode (α := J × Bool) a).elim 0 (fun j => d j.1)

theorem encodedComplexWitnessCoefficients_high_zero
    (V : J → ∀ i, TWord (N i) → ℂ) (d : J → ℕ)
    (hD : ∀ j i k, d j < ternaryWordDegree k → complexTernaryCoeff (V j i) k = 0)
    (a i : ℕ) (k : TWord (N i))
    (hk : encodedComplexWitnessDegrees d a < siteModeDegree k) :
    encodedComplexWitnessCoefficients V a i k = 0 := by
  unfold encodedComplexWitnessCoefficients encodedComplexWitnessDegrees at *
  cases h : Encodable.decode (α := J × Bool) a with
  | none => rfl
  | some j =>
    rw [h] at hk
    exact complexWitnessRealPart_degree _ _ _ (hD j.1 i) _ hk

theorem encodedComplexWitnessCoefficients_energy
    (V : J → ∀ i, TWord (N i) → ℂ)
    (hE : ∀ j i, CharacteristicQuantization.energy (tensorWordMass ternaryNoiseWeight) (V j i) ≤ 1)
    (a i : ℕ) :
    (∑ k, (encodedComplexWitnessCoefficients V a i k)^2) ≤ (1 : ℝ)^2 := by
  unfold encodedComplexWitnessCoefficients
  cases h : Encodable.decode (α := J × Bool) a with
  | none => simp
  | some j =>
    simpa using (complexWitnessRealPart_energy (V j.1 i) j.2).trans (hE j.1 i)

theorem encodedComplexWitnessCoefficients_read
    (V : J → ∀ i, TWord (N i) → ℂ) (q : J) (b : Bool) (i : ℕ) (j : Fin 3)
    (x : Fin (N i) → ternaryPhaseSupport) :
    jointHybridPolynomial (fun _ : Fin (N i) => false) j
      (encodedComplexWitnessCoefficients V (Encodable.encode (q,b)) i) x =
        complexWitnessRealPart (V q i) b (fun t => (x t).val j) := by
  have H : encodedComplexWitnessCoefficients V (Encodable.encode (q,b)) i =
      ternaryWordCoeff (complexWitnessRealPart (V q i) b) := by
    funext k
    simp [encodedComplexWitnessCoefficients,Encodable.encodek]
  rw [H]
  exact jointHybridPolynomial_allTernary_witness (V q i) b j x

#print axioms encodedComplexWitnessCoefficients_read
#print axioms encodedComplexWitnessCoefficients_energy
end Green17.PhaseHaar
