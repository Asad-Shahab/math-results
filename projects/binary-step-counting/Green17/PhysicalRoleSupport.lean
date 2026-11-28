module
public import Green17.TernaryLimitCrossGram
public import Green17.TernaryMixedRoleModel
public import Green17.TernaryPrimitiveCommonFloor

public section
open Filter Matrix WithLp
open scoped BigOperators InnerProductSpace Topology
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable {S A B : Type*} [Fintype S] [DecidableEq S]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- A tensor uses only physical sites in the indicated subset, in every slot. -/
@[expose] def gradeSiteSupported {d : ℕ} (P : Set S) (a : symmetricGrade (ι := S × A) d) : Prop :=
  ∀ u : Fin d → S × A, (∃ j, (u j).1 ∉ P) → a.val.ofLp u = 0

theorem roleTensorGrade_siteSupported {d : ℕ} (M : Matrix B A ℝ) (P : Set S)
    (a : symmetricGrade (ι := S × A) d) (ha : gradeSiteSupported P a) :
    gradeSiteSupported P (roleTensorGrade (siteBlockLift M) a) := by
  classical
  rintro u ⟨j,hj⟩
  change (wordTensor (siteBlockLift M) d *ᵥ a.val.ofLp) u = 0
  rw [Matrix.mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro v _
  by_cases h : (u j).1 = (v j).1
  · rw [ha v ⟨j,h ▸ hj⟩,mul_zero]
  · have h' : wordTensor (siteBlockLift M) d u v = 0 := by
      unfold wordTensor
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [siteBlockLift,h]
    rw [h',zero_mul]

theorem gradeSiteSupported_inner_zero {d : ℕ} (hd : 0 < d)
    (P Q : Set S) (hPQ : Disjoint P Q)
    (a b : symmetricGrade (ι := S × A) d)
    (ha : gradeSiteSupported P a) (hb : gradeSiteSupported Q b) :
    ⟪a,b⟫_ℝ = 0 := by
  let j : Fin d := ⟨0,hd⟩
  change inner ℝ a.val b.val = 0
  simp only [PiLp.inner_apply,Real.inner_apply]
  apply Finset.sum_eq_zero
  intro u _
  by_cases h : (u j).1 ∈ P
  · simp only [show b.val.ofLp u = 0 from hb u ⟨j, fun hq => Set.disjoint_left.mp hPQ h hq⟩,zero_mul,mul_zero]
  · simp only [show a.val.ofLp u = 0 from ha u ⟨j,h⟩,zero_mul,mul_zero]

/-- In every role, supported tensors stay on their physical sites. The two
groups remain exactly orthogonal even across different role embeddings. -/
theorem ternaryRoleSite_disjoint_inner {d : ℕ} (hd : 0 < d)
    (P Q : Set S) (hPQ : Disjoint P Q) (j l : Fin 3)
    (a b : symmetricGrade (ι := S × Fin 2) d)
    (ha : gradeSiteSupported P a) (hb : gradeSiteSupported Q b) :
    ⟪roleTensorGrade (ternaryRoleSite S j) a,roleTensorGrade (ternaryRoleSite S l) b⟫_ℝ = 0 :=
  gradeSiteSupported_inner_zero hd P Q hPQ _ _
    (roleTensorGrade_siteSupported _ P a ha) (roleTensorGrade_siteSupported _ Q b hb)

theorem ternaryRoleImage_disjoint_covariance
    (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (U : Ultrafilter ℕ) {d e : ℕ} (hd : 0 < d)
    (P Q : ∀ i, Set (S i)) (a : GradeFamilies (fun i => S i × Fin 2) d)
    (b : GradeFamilies (fun i => S i × Fin 2) e) (j l : Fin 3)
    (h : ∀ᶠ i in (U : Filter ℕ), Disjoint (P i) (Q i) ∧
       gradeSiteSupported (P i) (a.val i) ∧ gradeSiteSupported (Q i) (b.val i)) :
    primitivePairCovariance _ U (ternaryRoleImage S j a) (ternaryRoleImage S l b) = 0 := by
  by_cases he : e=d
  · subst e
    rw [primitivePairCovariance_same_grade _ U d]
    have H := HilbertUltra.tendsto_inner_familyClass _ U (ternaryRoleImage S j a) (ternaryRoleImage S l b)
    have hz : (fun i => inner ℝ ((ternaryRoleImage S j a).val i) ((ternaryRoleImage S l b).val i)) =ᶠ[(U : Filter ℕ)] (fun _ => 0) := by
      filter_upwards [h] with i hi
      exact ternaryRoleSite_disjoint_inner hd (P i) (Q i) hi.1 j l _ _ hi.2.1 hi.2.2
    rw [tendsto_nhds_unique (H.congr' hz) tendsto_const_nhds,mul_zero]
  · simp only [primitivePairCovariance,dite_eq_right he]

#print axioms ternaryRoleImage_disjoint_covariance
end Green17.PhaseHaar
