module
public import Green17.SwapBandStep

/-! The qualitative swap inverse with actual product witnesses on
a set of restrictions of uniformly positive probability. -/
public section
open scoped BigOperators
namespace Green17
open Classical

theorem qualitativeSwapInverse_witness (a B : ℝ) (ha : 0 < a) (hB : 0 < B) :
    ∃ p r m : ℝ, 0 < p ∧ p ≤ 1 ∧ 0 < r ∧ 0 < m ∧
      ∀ (I S : Type) [Fintype I] [DecidableEq I] [Fintype S]
        (w : I → S → ℝ) (f : (I → S) → ℂ),
        (∀ i x, 0 < w i x) → (∀ i, ∑ x, w i x = 1) →
        (∀ x, ‖f x‖ ≤ B) → wordL2Energy w f = 1 →
        a ≤ HalfSwapState.normalizedSwap w f →
        m ≤ ∑ z : BernoulliRestriction I S,
          if hasWordProductOverlap (fun i : {i : I // z.1 i = true} => w i.val)
            (maskSlice (fun i => z.1 i = true) f z.2) r then bernoulliRestrictionMass p w z else 0 := by
  have h := qualitativeSwapInverse a ha
  unfold SwapBandInverse at h
  obtain ⟨p,L,hp,hp₁,hL,hH⟩ := h B hB
  refine ⟨p,√(L/4),L/(2*B^2),hp,hp₁,by positivity,by positivity,?_⟩
  intro I S _ _ _ w f hw h1 hbound hE hscore
  exact bernoulliOverlap_witness_mass_of_le_density p p B L hp.le le_rfl hp₁ w f
    (fun i x => (hw i x).le) h1 hB hbound hL
    (hH I S w f hw h1 hbound hE hscore)

end Green17
#print axioms Green17.qualitativeSwapInverse_witness
