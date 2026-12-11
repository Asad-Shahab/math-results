module
public import Green17.PhaseSchmidtTransport

/-! The two low-residual spectral alternatives both yield a normalized
improving factor and an exact column probe. -/
public section
open scoped BigOperators
namespace Green17

theorem norm_fourthPhase (a : Fin 4) : ‖fourthPhase a‖ = 1 := by
  fin_cases a <;> simp [fourthPhase]

theorem normalized_schmidt_diagonal_probe {A J S K : Type*}
    [Fintype A] [Fintype J] [DecidableEq J] [Fintype S] [Fintype K] [DecidableEq K]
    (u : A → ℝ) (v : J → S → ℝ) (F : A → (J → S) → ℂ)
    (a : K → A → ℂ) (b : K → (J → S) → ℂ) (c : K → ℝ)
    (ha : ∀ i j, finiteWeightedInner u (a i) (a j) = if i=j then 1 else 0)
    (hb : ∀ i j, finiteWeightedInner (fun x : J → S => ∏ k, v k (x k)) (b i) (b j) =
      if i=j then 1 else 0)
    (hF : ∀ x y, F x y = ∑ i, (c i : ℂ) * (a i x * b i y)) (i : K) :
    (∑ x, u x * ‖a i x‖^2) = 1 ∧ wordL2Energy v (b i) = 1 ∧
      ∀ y, finiteWeightedInner u (fun x => F x y) (a i) = (c i : ℂ)* b i y := by
  have hA := ha i i
  have hB := hb i i
  simp only [ite_true,finiteWeightedInner_self] at hA hB
  refine ⟨?_,?_,schmidt_exact_column_component u F a b c ha hF i⟩
  · exact_mod_cast hA
  · unfold wordL2Energy
    exact_mod_cast hB

theorem normalized_schmidt_spectral_mix_probe {A J S K : Type*}
    [Fintype A] [Fintype J] [DecidableEq J] [Fintype S]
    [Fintype K] [DecidableEq K]
    (u : A → ℝ) (v : J → S → ℝ) (F : A → (J → S) → ℂ)
    (a : K → A → ℂ) (b : K → (J → S) → ℂ) (c : K → ℝ)
    (T : Finset K) (ρ M Q : ℝ)
    (hv : ∀ i x, 0 ≤ v i x) (hρ : 0 < ρ) (hM : 0 ≤ M)
    (ha : ∀ i j, finiteWeightedInner u (a i) (a j) = if i = j then 1 else 0)
    (hb : ∀ i j, finiteWeightedInner (fun x : J → S => ∏ k, v k (x k)) (b i) (b j) =
      if i = j then 1 else 0)
    (hc : ∀ i, 0 < c i) (hc₁ : ∑ i : ↥T, c i.val^2 ≤ 1)
    (hBound : ∀ (i : ↥T) x, ‖b i.val x‖ ≤ M/c i.val)
    (hF : ∀ x y, F x y = ∑ i, (c i : ℂ) * (a i x * b i y))
    (hQ : ρ^4 ≤ Q)
    (hmix : let p (i : ↥T) := c i.val^2
      let E (i j : ↥T) := wordSwapEnergy v (b i.val) (b j.val)
      Q ≤ spectralDiagonal p E+2*spectralOffDiagonal p E) :
    ∃ (G : A → ℂ) (H : (J → S) → ℂ) (d : ℝ),
      (∑ x, u x * ‖G x‖^2) = 1 ∧ wordL2Energy v H = 1 ∧
      Q ≤ wordSwapEnergy v H H ∧
      (∀ x, ‖H x‖ ≤ (Fintype.card (↥T) : ℝ)*M/ρ) ∧
      ρ/√(Fintype.card (↥T) : ℝ) ≤ d ∧
      ∀ y, finiteWeightedInner u (fun x => F x y) G = (d : ℂ)*H y := by
  classical
  have hQpos : 0 < Q := (pow_pos hρ 4).trans_le hQ
  let : Nonempty (↥T) := by
    by_contra! h
    let : IsEmpty (↥T) := h
    unfold spectralDiagonal spectralOffDiagonal at hmix
    simp at hmix
    exact (not_le_of_gt hQpos) hmix
  obtain ⟨ω,hω⟩ := phase_mix_exists_of_score v (fun i : ↥T => b i.val)
    (fun i => c i.val) Q hmix
  apply normalize_phaseSchmidt_column u v F a b c T (fourthPhase ∘ ω) ρ M Q
    hv hρ hM ha hb hc (fun i => norm_fourthPhase (ω i)) hc₁ hBound hF hQ
  have he : phaseMix (fun (i : ↥T) x => (c i.val : ℂ)*b i.val x) ω =
      fun x => ∑ i : ↥T, ((c i.val:ℂ)*fourthPhase (ω i))*b i.val x := by
    funext x
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he] at hω
  exact hω

end Green17
#print axioms Green17.normalized_schmidt_diagonal_probe
#print axioms Green17.normalized_schmidt_spectral_mix_probe
