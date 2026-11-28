module
public import Green17.TernaryCommonGramFloor
public import Green17.TernaryLimitCrossGram
public import Green17.MatrixPSDEntryLimit

public section
open Matrix WithLp Filter
open scoped Topology BigOperators InnerProductSpace MatrixOrder
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable {J : Type*} [Fintype J]

/-- The common diagonal covariance lower bound holds for any finite collection
of represented grade-d inputs, even with duplicate labels or singular Gram. -/
theorem ternaryLimitGram_common_floor (U : Ultrafilter ℕ) (d : ℕ)
    (r : J → Fin 3) (a : J → GradeFamilies (fun i => S i × Fin 2) d) :
    (Matrix.of (fun j k => ⟪gradeClass _ U d (ternaryRoleImage S (r j) (a j)),
                            gradeClass _ U d (ternaryRoleImage S (r k) (a k))⟫_ℝ) -
      ((1/2 : ℝ)^d) •
        (Matrix.of (fun j k => ⟪gradeClass _ U d (a j),gradeClass _ U d (a k)⟫_ℝ))).PosSemidef := by
  let A (i : ℕ) : Matrix (Fin d → S i × Fin 2) J ℝ :=
    fun x j => ((a j).val i).val.ofLp x
  let E (i : ℕ) := ternaryRoleColumns d r (A i)
  let M (i : ℕ) := (E i)ᵀ * E i - ((1/2 : ℝ)^d) • ((A i)ᵀ * A i)
  apply matrix_posSemidef_of_entry_tendsto (L := (U : Filter ℕ)) M _ (.of_forall fun i => ternaryRoleColumns_common_floor d r (A i))
  intro j k
  have h1 := HilbertUltra.tendsto_inner_familyClass _ U
    (ternaryRoleImage S (r j) (a j)) (ternaryRoleImage S (r k) (a k))
  have h2 := HilbertUltra.tendsto_inner_familyClass _ U (a j) (a k)
  have hE (i : ℕ) : ((E i)ᵀ * E i) j k =
      ⟪(ternaryRoleImage S (r j) (a j)).val i,(ternaryRoleImage S (r k) (a k)).val i⟫_ℝ := by
    change (∑ x, E i x j * E i x k) =
      inner ℝ ((ternaryRoleImage S (r j) (a j)).val i).val ((ternaryRoleImage S (r k) (a k)).val i).val
    rw [PiLp.inner_apply]
    simp only [Real.inner_apply]
    rfl
  have hA (i : ℕ) : ((A i)ᵀ * A i) j k = ⟪(a j).val i,(a k).val i⟫_ℝ := by
    change (∑ x, A i x j * A i x k) = inner ℝ ((a j).val i).val ((a k).val i).val
    rw [PiLp.inner_apply]
    simp only [Real.inner_apply,A]
  have hm (i : ℕ) : M i j k =
      ⟪(ternaryRoleImage S (r j) (a j)).val i,(ternaryRoleImage S (r k) (a k)).val i⟫_ℝ -
        ((1/2 : ℝ)^d) * ⟪(a j).val i,(a k).val i⟫_ℝ := by
    change ((E i)ᵀ * E i) j k - ((1/2 : ℝ)^d) * ((A i)ᵀ * A i) j k = _
    rw [hE,hA]
  simp only [hm]
  exact h1.sub (h2.const_mul _)

#print axioms ternaryLimitGram_common_floor
end Green17.PhaseHaar
