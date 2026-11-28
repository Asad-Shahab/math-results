module
public import Green17.CharacteristicIteration

/-! Bounded characteristic refinement starting with preexisting partition cells. -/
public section
open scoped BigOperators
namespace Green17.CharacteristicRefinement
open Green17 FiniteFactorEnergy CharacteristicQuantization
open Classical

theorem factorEnergy_relabel {X Y Z : Type*} [Fintype X] (w f : X → ℝ)
    (a : X → Y) (e : Y → Z) (he : Function.Injective e) :
    factorEnergy w f (fun x => e (a x)) = factorEnergy w f a := by
  unfold factorEnergy
  apply Finset.sum_congr rfl
  intro x _
  have hsum (g : X → ℝ) :
      (∑ y, @ite ℝ (e (a y) = e (a x)) (Classical.propDecidable _) (g y) 0) =
        ∑ y, @ite ℝ (a y = a x) (Classical.propDecidable _) (g y) 0 := by
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : a y = a x
    · simp [h]
    · have hn : e (a y) ≠ e (a x) := fun hh => h (he hh)
      simp [h,hn]
  simpa only [cellMean,cellMass] using congrArg (fun ij : ℝ × ℝ => w x * (ij.1 / ij.2)^2)
    (congrArg₂ Prod.mk (hsum (fun y => w y*f y)) (hsum w))

theorem factorEnergy_nested_snoc {X Y B : Type*} [Fintype X] {r : ℕ}
    (w f : X → ℝ) (old : X → Y) (a : X → Fin r → B) (b : X → B) :
    factorEnergy w f (fun x => (old x,Fin.snoc (α := fun _ => B) (a x) (b x))) =
      factorEnergy w f (fun x => ((old x,a x),b x)) := by
  let e (p : (Y × (Fin r → B)) × B) :=
    (p.1.1,Fin.snoc (α := fun _ => B) p.1.2 p.2)
  have he : Function.Injective e := by
    intro p q h
    apply Prod.ext
    · apply Prod.ext
      · exact congrArg (fun t : Y × (Fin (r+1) → B) => t.1) h
      · simpa [e] using congrArg (fun t : Y × (Fin (r+1) → B) => Fin.init t.2) h
    · simpa [e] using congrArg (fun t : Y × (Fin (r+1) → B) => t.2 (Fin.last r)) h
  exact factorEnergy_relabel w f (fun x => ((old x,a x),b x)) e he

/-- Uniform characteristic control starting with any finite partition. The
output label is explicitly the pair of the preexisting label and new grid labels. -/
theorem exists_ternary_characteristic_tuple_over (ε : ℝ) (hε : 0 < ε) :
    ∃ (N D : ℕ) (δ : ℝ), 0 < δ ∧ δ ≤ 1 ∧
      ∀ (n : ℕ) {Y : Type} [Fintype Y] (old : TWord n → Y)
        (f : TWord n → ℝ), (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) →
        ∃ (r : ℕ) (_ : r ≤ N) (A : TernaryCharacteristicTuple n D r δ),
          ∀ g h : TWord n → ℂ, (∀ x, ‖g x‖ ≤ 1) → (∀ x, ‖h x‖ ≤ 1) →
            ‖tensorCorr ternaryBaseMass g
              (residual (tensorWordMass ternaryNoiseWeight) f (fun x => (old x,A.label x))) h‖ < ε := by
  obtain ⟨D,δ,hδ,hδ1,step⟩ := ternary_characteristic_one_step_with_norm ε hε
  let c := δ^2/16
  have hc : 0 < c := by positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (1/c)
  have hN' : 1 < (N : ℝ)*c := (div_lt_iff₀ hc).mp hN
  refine ⟨N,D,δ,hδ,hδ1,?_⟩
  intro n Y inst old f hf0 hf1
  let w := tensorWordMass (n := n) ternaryNoiseWeight
  obtain ⟨hw,hw1⟩ := ternaryWordMass_mem n
  let S (r : ℕ) := TernaryCharacteristicTuple n D r δ
  let label (r : ℕ) (A : S r) (x : TWord n) := (old x,A.label x)
  let G (r : ℕ) (A : S r) :=
    ∀ g h : TWord n → ℂ, (∀ x, ‖g x‖ ≤ 1) → (∀ x, ‖h x‖ ≤ 1) →
      ‖tensorCorr ternaryBaseMass g (residual w f (label r A)) h‖ < ε
  let E (r : ℕ) (A : S r) := factorEnergy w f (label r A)
  have next (r : ℕ) (A : S r) (hbad : ¬G r A) : ∃ B : S (r+1), E r A+c ≤ E (r+1) B := by
    have hbad' : ∃ (g h : TWord n → ℂ) (_ : ∀ x, ‖g x‖ ≤ 1) (_ : ∀ x, ‖h x‖ ≤ 1),
        ε ≤ ‖tensorCorr ternaryBaseMass g (residual w f (label r A)) h‖ := by
      simpa only [G,not_forall,not_imp,not_lt] using hbad
    obtain ⟨g,h,hg,hh,hfail⟩ := hbad'
    obtain ⟨P,L,b,hP,hL,hLE,hb,hgain⟩ :=
      step n (Y := Y × (Fin r → ↥(bins (4/δ) (δ/8)))) f (label r A) g h hf0 hf1 hg hh hfail
    refine ⟨A.extend P L b hP hL hLE hb,?_⟩
    exact hgain.trans_eq (factorEnergy_nested_snoc w f old A.label b).symm
  exact bounded_energy_induction S E G (TernaryCharacteristicTuple.empty n D δ) c
    ((factorEnergy_mem w f (label 0 (TernaryCharacteristicTuple.empty n D δ)) hw hw1 hf0 hf1).1)
    (fun r A => (factorEnergy_mem w f (label r A) hw hw1 hf0 hf1).2) next N hN'

#print axioms exists_ternary_characteristic_tuple_over
end Green17.CharacteristicRefinement
