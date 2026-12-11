module
public import Green17.HalfActionRestriction

/-! A successful walk of arbitrary adaptive states tracks the exact fixed
time restriction, provided its transition freezes the specified letters. -/
public section
open scoped BigOperators
namespace Green17

@[expose] def halfRemember {I S : Type*} (o : I → Option S) (a : HalfAction I S) :
    I → Option S :=
  fun i => match o i with
    | some z => some z
    | none => if (a i).1 then none else some (a i).2

@[expose] def halfRun {I S : Type*} : (t : ℕ) →
    (I → Option S) → (Fin t → HalfAction I S) → I → Option S
  | 0, o, _ => o
  | t+1, o, a => halfRun t (halfRemember o (a 0)) (fun j => a j.succ)

theorem halfRun_eq {I S : Type*} (t : ℕ) (o : I → Option S)
    (a : Fin t → HalfAction I S) (i : I) :
    halfRun t o a i = (o i).or (halfActionOutput a i) := by
  induction t generalizing o with
  | zero => cases h : o i <;> simp [halfRun,halfActionOutput,halfActionRow,h]
  | succ t ih =>
    rw [halfRun,ih]
    cases h : o i <;> cases hb : (a 0 i).1 <;>
      simp [halfRemember,halfActionOutput,halfActionRow,h,hb]

theorem halfRun_initial {I S : Type*} (t : ℕ) (a : Fin t → HalfAction I S) :
    halfRun t (fun _ => none) a = halfActionOutput a := by
  funext i
  simp [halfRun_eq]

@[expose] def actionWalk {State Z : Type*} (step : State → Z → State) :
    (t : ℕ) → State → (Fin t → Z) → State
  | 0, s, _ => s
  | t+1, s, a => actionWalk step t (step s (a 0)) (fun j => a j.succ)

theorem actionWalk_tracking_of_firstStop {I S State : Type*}
    (step : State → HalfAction I S → State) (stop : State → Prop)
    (good : State → HalfAction I S → Prop) (track : State → I → Option S)
    (ht : ∀ s a, ¬stop s → good s a → track (step s a) = halfRemember (track s) a)
    (t : ℕ) (s : State) (a : Fin t → HalfAction I S)
    (ha : isFirstStopOnWord step stop good t s a) :
    track (actionWalk step t s a) = halfRun t (track s) a := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    obtain ⟨h1,h2,h3⟩ := ha
    rw [actionWalk, halfRun, ih _ _ h3, ht s (a 0) h1 h2]

theorem actionWalk_terminal_of_firstStop {State Z : Type*}
    (step : State → Z → State) (stop : State → Prop) (good : State → Z → Prop)
    (Inv : State → Prop) (hg : ∀ s z, Inv s → ¬stop s → good s z → Inv (step s z))
    (t : ℕ) (s : State) (hs : Inv s) (a : Fin t → Z)
    (ha : isFirstStopOnWord step stop good t s a) :
    Inv (actionWalk step t s a) ∧ stop (actionWalk step t s a) := by
  induction t generalizing s with
  | zero => exact ⟨hs,ha⟩
  | succ t ih =>
    obtain ⟨h1,h2,h3⟩ := ha
    exact ih _ (hg s (a 0) hs h1 h2) _ h3

end Green17
#print axioms Green17.halfRun_eq
#print axioms Green17.actionWalk_tracking_of_firstStop
#print axioms Green17.actionWalk_terminal_of_firstStop
