module
public import Green17.SortedPhysicalFeatures

public section
open MeasureTheory
open scoped BigOperators
namespace Green17.PhaseHaar

variable {n : ℕ} {J : Type*} [Fintype J]

@[expose] noncomputable def hybridCharacteristic (b : Fin n → Bool)
    (c : J → (Fin n → Fin 3) → ℝ) (role : J → Fin 3) (β : J → ℝ) (t : ℝ) : ℂ :=
  ∫ x, smoothPhase t (∑ j, β j * jointHybridPolynomial b (role j) (c j) x) ∂jointHybridLaw b

theorem hybridCharacteristic_roleCoeffs (b : Fin (n+1) → Bool)
    (c : J → (Fin (n+1) → Fin 3) → ℝ) (role : J → Fin 3) (β : J → ℝ) (t : ℝ) :
    hybridCharacteristic b c role β t = jointHybridPhaseValue b (hybridTestRoleCoefficients c role β t) := by
  unfold hybridCharacteristic jointHybridPhaseValue jointHybridTestPhase
  simp only [jointHybridPolynomial_combine, smoothPhase_scale]

theorem hybridCharacteristic_selective (L R : Fin n → Bool)
    (hmono : ∀ i, L i = true → R i = true) (c : J → (Fin n → Fin 3) → ℝ)
    (role : J → Fin 3) (β : J → ℝ) (t : ℝ) (d : ℕ)
    (hd : ∀ j w, d < siteModeDegree w → c j w = 0)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hmax : ∀ i, L i ≠ R i → ∀ r,
      modeInfluence (hybridTestRoleCoefficients c role β t r) i ≤ δ) :
    dist (hybridCharacteristic L c role β t) (hybridCharacteristic R c role β t) ≤
      (216*36^(2*d):ℝ) * Real.sqrt δ * (d : ℝ) *
        ∑ r, ∑ w, (hybridTestRoleCoefficients c role β t r w)^2 := by
  cases n with
  | zero =>
    have h : L = R := funext fun i => i.elim0
    rw [h,dist_self]
    positivity
  | succ n =>
    rw [dist_comm,dist_eq_norm,hybridCharacteristic_roleCoeffs,hybridCharacteristic_roleCoeffs]
    exact jointHybrid_replace_selective_maxInfluence L R hmono _
      d (hybridTestRoleCoefficients_degree c role β t d
        (fun j w h => hd j w (by rwa [siteModeDegree_eq_varyingDegree]))) δ hδ hmax

#print axioms hybridCharacteristic_selective
end Green17.PhaseHaar
