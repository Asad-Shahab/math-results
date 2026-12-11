module
public import Green17.PrimitiveWickRecurrence

public section
open Filter WithLp
open scoped BigOperators Topology Matrix.Norms.L2Operator InnerProductSpace
namespace Green17.SymmetricChaos

/-- If the incoming primitive exceeds the total degree of the old tensor,
every positive contraction is proper and only the inserted top term survives. -/
theorem primitive_wick_step_shorter
    {I : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
    (U : Ultrafilter I) {d e : ℕ} (he : e < d)
    (A : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) d))
    (hA : HilbertUltra.familyClass _ U A ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U d))ᗮ)
    (T : ∀ i, (Fin e → ιs i) → ℝ) (C : ℝ)
    (ht : ∀ᶠ i in (U : Filter I), wordNorm (T i) ≤ C) :
    Tendsto (fun i =>
      ‖(∑ r : Fin (min d e + 1), productTermL2 (A.val i).val.ofLp (symmetrize (T i)) r) -
        chaosL2 (appendTensor (A.val i).val.ofLp (T i))‖) (U : Filter I) (𝓝 0) := by
  classical
  let P : Finset (Fin (min d e+1)) := Finset.univ.erase 0
  obtain ⟨C₀,hC₀⟩ := A.property
  have ha : ∀ᶠ i in (U : Filter I), wordNorm (A.val i).val.ofLp ≤ C₀ :=
    Filter.Eventually.of_forall fun i => by
      rw [wordNorm_eq_toLp_norm]
      exact hC₀ i
  have ht' : ∀ᶠ i in (U : Filter I), wordNorm (symmetrize (T i)) ≤ C :=
    ht.mono fun i h => (wordNorm_symmetrize_le _).trans h
  have hh := tendsto_product_minus_survivors
    (A := fun i => (A.val i).val.ofLp) (B := fun i => symmetrize (T i)) ha ht' P
    (fun r hr => Or.inl (by
      have hr0 : r ≠ 0 := (Finset.mem_erase.mp hr).1
      have hr0' : r.val ≠ 0 := fun h => hr0 (Fin.ext h)
      have hrd : r.val ≤ e := (Nat.lt_succ_iff.mp r.isLt).trans (min_le_right d e)
      exact primitive_tendsto_transport_flatten ιs U (leftSize r) (by omega) (by omega) A hA))
  have hp : (Finset.univ \ P) = ({0} : Finset (Fin (min d e+1))) := by
    ext r
    simp [P]
  convert hh using 1
  funext i
  rw [hp, Finset.sum_singleton, productTerm_zero, chaosL2_appendTensor_symmetrize_right]

#print axioms primitive_wick_step_shorter
end Green17.SymmetricChaos
