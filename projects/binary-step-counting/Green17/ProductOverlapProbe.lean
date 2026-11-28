module
public import Green17.BernoulliOverlapEvent

/-! An arbitrary unit-L2 Schmidt probe can be removed by freezing
its full coordinate block, without paying a sup-norm loss in the
expected squared product overlap. -/
public section
open scoped BigOperators
namespace Green17

theorem wordProductOverlapSq_probe_freeze {A J S : Type*}
    [Fintype A] [Fintype J] [DecidableEq J] [Fintype S]
    (u : A → ℝ) (v : J → S → ℝ)
    (F : A → (J → S) → ℂ) (H : (J → S) → ℂ)
    (g : A → ℂ) (c : ℂ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ j a, 0 ≤ v j a) (hv₁ : ∀ j, ∑ a, v j a = 1)
    (hg : (∑ x, u x * ‖g x‖^2) = 1)
    (h : ∀ P : (J → S) → ℂ,
      finiteWeightedInner (fun z : A × (J → S) => u z.1 * ∏ j, v j (z.2 j))
        (fun z => F z.1 z.2) (fun z => g z.1 * P z.2) =
      c * finiteWeightedInner (fun y : J → S => ∏ j, v j (y j)) H P) :
    wordProductOverlapSq v H * ‖c‖^2 ≤ ∑ x, u x * wordProductOverlapSq v (F x) := by
  by_cases hc : c = 0
  · simp only [hc,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (hu x) (wordProductOverlapSq_nonneg _ _ hv hv₁)
  · have hc₂ : 0 < ‖c‖^2 := pow_pos (norm_pos_iff.mpr hc) _
    apply (le_div_iff₀ hc₂).mp
    unfold wordProductOverlapSq at ⊢
    apply csSup_le
    · exact ⟨_,fun _ _ => 1,wordProductOverlapSq_factor_one v hv₁,rfl⟩
    · rintro _ ⟨q,hq,rfl⟩
      apply (le_div_iff₀ hc₂).mpr
      let w (y : J → S) := ∏ j, v j (y j)
      let G (x : A) := finiteWeightedInner w (F x) (wordProductTest q)
      have hG : finiteWeightedInner u G g =
          c * finiteWeightedInner w H (wordProductTest q) := by
        rw [← finiteWeightedInner_rect_right u w F g (wordProductTest q)]
        exact h _
      have hb := finiteWeightedInner_norm_sq_le_weightedSq u G g hu
      rw [hG, hg, mul_one, norm_mul, mul_pow, mul_comm] at hb
      refine hb.trans ?_
      apply Finset.sum_le_sum
      intro x _
      exact mul_le_mul_of_nonneg_left (wordProductOverlapSq_test_le v (F x) hv q hq) (hu x)

end Green17
#print axioms Green17.wordProductOverlapSq_probe_freeze
