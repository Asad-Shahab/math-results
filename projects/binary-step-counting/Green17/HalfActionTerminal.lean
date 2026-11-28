module
public import Green17.HalfActionTracking

/-! A stopping-time success bound becomes a deterministic-density
Bernoulli overlap bound, without conditioning the mask law. -/
public section
open scoped BigOperators
namespace Green17
open Classical

theorem halfAction_terminal_overlap {I S State : Type*}
    [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (step : State → HalfAction I S → State) (stop : State → Prop)
    (good : State → HalfAction I S → Prop) (track : State → I → Option S)
    (Inv : State → Prop) (V : State → ℝ) (C inc b L : ℝ)
    (w : I → S → ℝ) (f : (I → S) → ℂ)
    (hw : ∀ i x, 0 ≤ w i x) (h1 : ∀ i, ∑ x, w i x = 1)
    (ht : ∀ s a, ¬stop s → good s a → track (step s a) = halfRemember (track s) a)
    (hcap : ∀ s, Inv s → ¬stop s → V s ≤ C)
    (hg : ∀ s a, Inv s → ¬stop s → good s a →
      Inv (step s a) ∧ V s + inc ≤ V (step s a))
    (hb : 0 ≤ b) (hb₁ : b ≤ 1) (hL : 0 ≤ L)
    (hsucc : ∀ s, Inv s → ¬stop s →
      b ≤ ∑ a, if good s a then halfActionMass w a else 0)
    (hterminal : ∀ s, Inv s → stop s →
      let r := optionAsRestriction (track s)
      L ≤ wordProductOverlapSq (fun i : {i : I // r.1 i = true} => w i.val)
        (maskSlice (fun i => r.1 i = true) f r.2))
    (N : ℕ) (s : State) (hs : Inv s) (hinit : track s = fun _ => none)
    (hV : C < V s + N*inc) :
    (b^N / (N+1 : ℝ)) * L ≤ bernoulliMaskOverlapSq ((1/2)^N) w f := by
  classical
  let F (r : BernoulliRestriction I S) := wordProductOverlapSq
    (fun i : {i : I // r.1 i = true} => w i.val) (maskSlice (fun i => r.1 i = true) f r.2)
  have hp := halfActionMass_nonneg w hw
  obtain ⟨t,htN,htmass⟩ := exists_firstStopMass_ge_pow_of_potential_cap
    (fun _ => halfActionMass w) step stop good Inv V C inc b hcap hg hb hb₁ (fun _ => hp) hsucc N s hs hV
  have hbound := firstStopMass_mul_le_actionWordExpectation
    (halfActionMass w) step stop good t s L
    (fun a => F (optionAsRestriction (halfActionOutput a))) hp
    (fun a => by
      let r := optionAsRestriction (halfActionOutput a)
      change 0 ≤ wordProductOverlapSq (fun i : {i : I // r.1 i = true} => w i.val)
        (maskSlice (fun i => r.1 i = true) f r.2)
      exact wordProductOverlapSq_nonneg _ _ (fun i => hw i.val) (fun i => h1 i.val))
    (fun a ha => by
      have hwalk := actionWalk_tracking_of_firstStop step stop good track ht t s a ha
      rw [hinit, halfRun_initial] at hwalk
      rw [← hwalk]
      obtain ⟨hInv,hstop⟩ := actionWalk_terminal_of_firstStop step stop good Inv
        (fun s a hs hns hgood => (hg s a hs hns hgood).1) t s hs a ha
      exact hterminal _ hInv hstop)
  rw [halfAction_restriction_expectation w h1 t F] at hbound
  have H : (b^N / (N+1 : ℝ)) * L ≤ bernoulliMaskOverlapSq ((1/2)^t) w f := by
    rw [bernoulliMaskOverlapSq_eq_restrictionSum]
    exact (mul_le_mul_of_nonneg_right htmass hL).trans hbound
  refine H.trans (bernoulliMaskOverlapSq_anti ((1/2)^N) ((1/2)^t)
    (by positivity) ?_ (pow_le_one₀ (by norm_num) (by norm_num)) w f hw h1)
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) htN

end Green17
#print axioms Green17.halfAction_terminal_overlap
