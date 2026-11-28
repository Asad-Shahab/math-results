module
public import Green17.CommonRoleFactorTransfer
public import Green17.InfiniteRawProductSplit

public section
open MeasureTheory Filter
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.PrefixHitting

@[expose] noncomputable def residualLaterPairRead (m : ℕ) (j : Fin 3) (x : ℕ → ℝ) :
    (ℕ → ℝ) × RawLater (ℝ × ℝ) m :=
  (residualRoleRead j x,rawTail m (residualRolePairRead j x))

theorem measurable_residualLaterPairRead (m : ℕ) (j : Fin 3) :
    Measurable (residualLaterPairRead m j) :=
  (measurable_coordinateRelabel _).prodMk ((measurable_rawTail m).comp
    (Measurable.of_eval fun r => (rawBlockRolePair_preserving j).measurable.comp (measurable_residualRawBlock r)))

@[expose] def residualLaterKey (m : ℕ) := ComplementResidualIndex ⊕ ({r : ℕ // m ≤ r} × Fin 2)

@[expose] def residualLaterLabel (m : ℕ) : residualLaterKey m → GlobalResidualLabel
  | .inl k => .inr (.inr k)
  | .inr p => .inl (p.1.val,p.2)

@[expose] def residualLaterEval (m : ℕ)
    (z : (ℕ → ℝ) × RawLater (ℝ × ℝ) m) (k : residualLaterKey m) : ℝ :=
  match k with
  | .inl k => z.1 (Encodable.encode k)
  | .inr (r,k) => if k = 0 then (z.2 r).1 else (z.2 r).2

theorem measurable_residualLaterEval (m : ℕ) (k : residualLaterKey m) :
    Measurable (fun z => residualLaterEval m z k) := by
  rcases k with k | ⟨r,k⟩
  · exact (measurable_pi_apply _).comp measurable_fst
  · by_cases h : k = 0
    · simp only [residualLaterEval,h,ite_true]
      exact measurable_fst.comp ((measurable_pi_apply _).comp measurable_snd)
    · simp only [residualLaterEval,h,ite_false]
      exact measurable_snd.comp ((measurable_pi_apply _).comp measurable_snd)

theorem residualLaterEval_onRole (m : ℕ) (j : Fin 3) (x : ℕ → ℝ) (k : residualLaterKey m) :
    residualLaterEval m (residualLaterPairRead m j x) k =
      x (ternaryMixedRoleLabel (residualLaterLabel m k) j) := by
  rcases k with k | ⟨r,k⟩
  · unfold residualLaterEval residualLaterPairRead residualRoleRead coordinateRelabel residualKeyAt
    change x (ternaryMixedRoleLabel (Sum.inr (Sum.inr ((Encodable.decode
      (Encodable.encode k)).getD (Sum.inr ()))) : GlobalResidualLabel) j) = _
    rw [Encodable.encodek]
    rfl
  · fin_cases k <;> rfl

theorem residualTailRead_factor (m : ℕ) (j : Fin 3) :
    ∃ f : ((ℕ → ℝ) × RawLater (ℝ × ℝ) m) → (residualTailCoordinates m j → ℝ),
      Measurable f ∧ wickRestrict (residualTailCoordinates m j) = f ∘ residualLaterPairRead m j := by
  classical
  have h (p : residualTailCoordinates m j) :
      ∃ k : residualLaterKey m, p.val = ternaryMixedRoleLabel (residualLaterLabel m k) j := by
    obtain hp | hp := p.property
    · obtain ⟨l,hl⟩ := hp
      exact ⟨.inl l, hl.symm⟩
    · obtain ⟨l,hl⟩ := hp
      exact ⟨.inr (⟨l.val.1,l.property⟩,l.val.2), hl.symm⟩
  choose k hk using h
  let f (z : (ℕ → ℝ) × RawLater (ℝ × ℝ) m) (p : residualTailCoordinates m j) :=
    residualLaterEval m z (k p)
  refine ⟨f,Measurable.of_eval (fun p => measurable_residualLaterEval m (k p)),?_⟩
  funext x p
  change x p.val = residualLaterEval m (residualLaterPairRead m j x) (k p)
  rw [residualLaterEval_onRole,hk]

@[expose] def residualLaterFromWhole (m : ℕ) (x : ℕ → ℝ) :
    (ℕ → ℝ) × RawLater (ℝ × ℝ) m :=
  ((fun n => x (Encodable.encode (residualLaterLabel m (.inl (residualKeyAt n))))),
    fun t => (x (Encodable.encode (residualLaterLabel m (.inr (t,0)))),
      x (Encodable.encode (residualLaterLabel m (.inr (t,1))))))

theorem measurable_residualLaterFromWhole (m : ℕ) : Measurable (residualLaterFromWhole m) :=
  (Measurable.of_eval fun _ => measurable_pi_apply _).prodMk
    (Measurable.of_eval fun _ => (measurable_pi_apply _).prodMk (measurable_pi_apply _))

theorem residualLaterPairRead_of_enlarged (m : ℕ) (j : Fin 3) :
    residualLaterPairRead m j = residualLaterFromWhole m ∘ enlargedRoleRead j := by
  funext x
  apply Prod.ext
  · funext n
    change x (ternaryMixedRoleLabel (Sum.inr (Sum.inr (residualKeyAt n)) : GlobalResidualLabel) j) =
      enlargedRoleRead j x (Encodable.encode (residualLaterLabel m (.inl (residualKeyAt n))))
    rw [enlargedRoleRead_key]
    rfl
  · funext t
    apply Prod.ext
    · change x (ternaryMixedRoleLabel (Sum.inl (t.val,0) : GlobalResidualLabel) j) =
        enlargedRoleRead j x (Encodable.encode (residualLaterLabel m (.inr (t,0))))
      rw [enlargedRoleRead_key]
      rfl
    · change x (ternaryMixedRoleLabel (Sum.inl (t.val,1) : GlobalResidualLabel) j) =
        enlargedRoleRead j x (Encodable.encode (residualLaterLabel m (.inr (t,1))))
      rw [enlargedRoleRead_key]
      rfl

#print axioms residualLaterPairRead_of_enlarged
#print axioms residualTailRead_factor
end Green17.PhaseHaar
