module
public import Green17.GlobalCommonRoleCoefficients
public import Green17.ResidualRoleProduct

public section
open Filter MeasureTheory
namespace Green17.SymmetricChaos

/-- Any a.e. factorization established in one role holds with the same
measurable functions in all roles having the same observation law. -/
theorem role_factor_ae_of_sameLaw {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) (p q : Ω → X) (hp : Measurable p) (hq : Measurable q)
    (hL : μ.map p = μ.map q) (f g : X → ℝ) (hf : Measurable f) (hg : Measurable g)
    (h : f ∘ p =ᵐ[μ] g ∘ p) : f ∘ q =ᵐ[μ] g ∘ q := by
  have hS := measurableSet_eq_fun hf hg
  have H := (ae_map_iff hp.aemeasurable hS).2 h
  rw [hL] at H
  exact ae_of_ae_map hq.aemeasurable H

#print axioms role_factor_ae_of_sameLaw
end Green17.SymmetricChaos

namespace Green17.PhaseHaar
open Green17.SymmetricChaos

@[expose] def enlargedRoleKeyAt (n : ℕ) : GlobalResidualLabel :=
  (Encodable.decode (α := GlobalResidualLabel) n).getD (.inl (0,0))

@[expose] def enlargedRoleRead (j : Fin 3) : (ℕ → ℝ) → ℕ → ℝ :=
  coordinateRelabel (fun n => ternaryMixedRoleLabel (enlargedRoleKeyAt n) j)

theorem enlargedRoleKeyAt_encode (k : GlobalResidualLabel) :
    enlargedRoleKeyAt (Encodable.encode k) = k := by
  rw [enlargedRoleKeyAt,Encodable.encodek]
  rfl

theorem enlargedRoleRead_key (j : Fin 3) (x : ℕ → ℝ) (k : GlobalResidualLabel) :
    enlargedRoleRead j x (Encodable.encode k) = x (ternaryMixedRoleLabel k j) := by
  unfold enlargedRoleRead coordinateRelabel
  change x (ternaryMixedRoleLabel (enlargedRoleKeyAt (Encodable.encode k)) j) = _
  rw [enlargedRoleKeyAt_encode]

theorem wholeRoleRead_of_enlarged (j : Fin 3) :
    wholeRoleRead j ∘ coordinateRelabel complementResidualRename =
      coordinateRelabel (fun n => Encodable.encode (complementResidualEmbed (wholeRoleKeyAt n))) ∘
        enlargedRoleRead j := by
  funext x n
  change x (complementResidualRename (ternaryMixedRoleLabel (wholeRoleKeyAt n) j)) =
    enlargedRoleRead j x (Encodable.encode (complementResidualEmbed (wholeRoleKeyAt n)))
  rw [enlargedRoleRead_key,complementResidualRename_role]

theorem residualTailRead_of_enlarged (m : ℕ) (j : Fin 3) :
    ∃ f : (ℕ → ℝ) → (residualTailCoordinates m j → ℝ), Measurable f ∧
      wickRestrict (residualTailCoordinates m j) = f ∘ enlargedRoleRead j := by
  classical
  have h (p : residualTailCoordinates m j) :
      ∃ k : GlobalResidualLabel, p.val = ternaryMixedRoleLabel k j := by
    obtain hp | hp := p.property
    · obtain ⟨l,hl⟩ := hp
      exact ⟨.inr (.inr l), hl.symm⟩
    · obtain ⟨l,hl⟩ := hp
      exact ⟨.inl l.val, hl.symm⟩
  choose k hk using h
  let f (x : ℕ → ℝ) (p : residualTailCoordinates m j) := x (Encodable.encode (k p))
  refine ⟨f,Measurable.of_eval (fun p => measurable_pi_apply _),?_⟩
  funext x p
  change x p.val = enlargedRoleRead j x (Encodable.encode (k p))
  rw [enlargedRoleRead_key,hk]

#print axioms wholeRoleRead_of_enlarged
end Green17.PhaseHaar
