module
public import Green17.RoleTensorTopProduct

public section
open Matrix WithLp
open scoped BigOperators
namespace Green17.SymmetricChaos

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem wordTensor_mulVec_symmetrize (M : Matrix B A ℝ) {d : ℕ}
    (a : (Fin d → A) → ℝ) :
    wordTensor M d *ᵥ symmetrize a = symmetrize (wordTensor M d *ᵥ a) := by
  funext u
  change (∑ v, wordTensor M d u v * symmetrize a v) = _
  unfold symmetrize
  calc
    _ = (d.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin d), ∑ v : Fin d → A,
        wordTensor M d u v * a (v ∘ σ) := by
      calc
        _ = ∑ v : Fin d → A, ∑ σ : Equiv.Perm (Fin d),
            (d.factorial : ℝ)⁻¹ * (wordTensor M d u v * a (v ∘ σ)) := by
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun σ _ => ?_))
          ring
        _ = _ := by
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum]
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro σ _
      change (∑ v, wordTensor M d u v * a (v ∘ σ)) =
        ∑ v, wordTensor M d (u ∘ σ) v * a v
      calc
        _ = ∑ v, wordTensor M d (u ∘ σ) (v ∘ σ) * a (v ∘ σ) := by
          simp only [wordTensor_perm]
        _ = _ := sum_wordPerm (fun v => wordTensor M d (u ∘ σ) v * a v) σ

@[expose] noncomputable def roleTensorGrade (M : Matrix B A ℝ) {d : ℕ}
    (a : symmetricGrade (ι := A) d) : symmetricGrade (ι := B) d :=
  ⟨toLp 2 (wordTensor M d *ᵥ a.val.ofLp),wordTensor_symmetry M a.property⟩

theorem roleTensorGrade_concat (M : Matrix B A ℝ) {p q : ℕ}
    (a : symmetricGrade (ι := A) p) (b : symmetricGrade (ι := A) q) :
    roleTensorGrade M (concatGrade a b) =
      concatGrade (roleTensorGrade M a) (roleTensorGrade M b) := by
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  change wordTensor M (p+q) *ᵥ symmetrize (appendTensor a.val.ofLp b.val.ofLp) =
    symmetrize (appendTensor (wordTensor M p *ᵥ a.val.ofLp) (wordTensor M q *ᵥ b.val.ofLp))
  rw [wordTensor_mulVec_symmetrize,wordTensor_mulVec_appendTensor]

#print axioms roleTensorGrade_concat
end Green17.SymmetricChaos
