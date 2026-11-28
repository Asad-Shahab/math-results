module
public import Green17.CanonicalWickList
public import Green17.CanonicalPrimitiveLimitStep

public section
open Filter WithLp
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos

variable {I J : Type*}
variable (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]

@[expose] noncomputable def primitiveListCovariance (U : Ultrafilter I) (D : J → ℕ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (a b : J) : ℝ :=
  if h : D b = D a then primitiveCovarianceLimit ιs U h (B a) (B b) else 0

theorem slot_degree_le_total (D : J → ℕ) (L : List J) {e : ℕ}
    (tag : Fin e → Fin L.length)
    (enum : ∀ j, Fin (D (L.get j)) ≃ {x // tag x = j}) (j : Fin L.length) :
    D (L.get j) ≤ e := by
  have h := Fintype.card_le_of_injective (fun x => (enum j x).val)
    (fun _ _ h => (enum j).injective (Subtype.ext h))
  simpa only [Fintype.card_fin] using h

theorem primitiveListMatchedSum (U : Ultrafilter I) (D : J → ℕ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (a : J) (L : List J) {q : ℕ} (tag : Fin (q+D a) → Fin L.length)
    (enum : ∀ j, Fin (D (L.get j)) ≃ {x // tag x = j}) (i : I) :
    (∑ j : EqualGrade tag, primitiveCovarianceLimit ιs U
        (oldDegree_eq_matched tag (fun k => D (L.get k)) enum j) (B a) (B (L.get j.val)) •
        canonicalWickL2 (fun k : {k : Fin L.length // k ≠ j.val} => D (L.get k.val))
          (fun k => ((B (L.get k.val)).val i).val.ofLp)) =
      ∑ j : Fin L.length, primitiveListCovariance ιs U D B a (L.get j) •
        canonicalListWickL2 D (fun b => ((B b).val i).val.ofLp) (L.eraseIdx j.val) := by
  classical
  let V := fun j : Fin L.length =>
    primitiveListCovariance ιs U D B a (L.get j) •
      canonicalListWickL2 D (fun b => ((B b).val i).val.ofLp) (L.eraseIdx j.val)
  have hf (j : Fin L.length) : Fintype.card {x // tag x = j} = D (L.get j) := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr (enum j)).symm
  calc
    _ = ∑ j : EqualGrade tag, V j.val := by
      apply Finset.sum_congr rfl
      intro j _
      rw [canonicalListWick_erase D (fun b => ((B b).val i).val.ofLp) L j.val]
      unfold V primitiveListCovariance
      rw [dite_eq_left (oldDegree_eq_matched tag (fun k => D (L.get k)) enum j)]
    _ = ∑ j, if Fintype.card {x // tag x = j} = D a then V j else 0 := by
      have h := Finset.sum_subtype_eq_sum_filter (s := (Finset.univ : Finset (Fin L.length)))
        (p := fun j => Fintype.card {x // tag x = j} = D a) V
      simpa only [Finset.subtype_univ, Finset.sum_filter] using h
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      change (if _ then V j else 0) = V j
      by_cases hj : D (L.get j) = D a
      · rw [hf, ite_eq_left hj]
      · rw [hf, ite_eq_right hj]
        change 0 = primitiveListCovariance ιs U D B a (L.get j) • _
        unfold primitiveListCovariance
        rw [dite_eq_right hj, zero_smul]

/-- The one-step Wick rule indexed directly by positions of a list.
It includes heterogeneous grades and repeated primitive names. -/
theorem primitiveList_wick_step_layout
    (U : Ultrafilter I) (D : J → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (a : J) (L : List J) {e : ℕ} (tag : Fin e → Fin L.length)
    (enum : ∀ j, Fin (D (L.get j)) ≃ {x // tag x = j}) :
    let f := fun i j => ((B j).val i).val.ofLp
    Tendsto (fun i => ‖(∑ r : Fin (min (D a) e+1), productTermL2 (f i a)
      (symmetrize (literalTensorOfArrays tag (fun j => D (L.get j)) enum
        (fun j => f i (L.get j)))) r) -
      (canonicalListWickL2 D (f i) (a::L) +
        ∑ j : Fin L.length, primitiveListCovariance ιs U D B a (L.get j) •
          canonicalListWickL2 D (f i) (L.eraseIdx j.val))‖) (U : Filter I) (𝓝 0) := by
  classical
  dsimp only
  by_cases hs : e < D a
  · let T := fun i => literalTensorOfArrays tag (fun j => D (L.get j)) enum
      (fun j => ((B (L.get j)).val i).val.ofLp)
    choose C hC using (fun j : Fin L.length => (B (L.get j)).property)
    have hT : ∀ᶠ i in (U : Filter I), wordNorm (T i) ≤ ∏ j, C j := by
      filter_upwards with i
      change arrayNorm (T i) ≤ _
      unfold T literalTensorOfArrays
      rw [arrayNorm_labeledTensor]
      apply Finset.prod_le_prod₀ (fun j _ => Real.sqrt_nonneg _)
      intro j _
      change arrayNorm (fun z => ((B (L.get j)).val i).val.ofLp (z ∘ enum j)) ≤ C j
      rw [arrayNorm_relabel (enum j)]
      change wordNorm ((B (L.get j)).val i).val.ofLp ≤ C j
      rw [wordNorm_eq_toLp_norm]
      exact hC j i
    have h := primitive_wick_step_shorter ιs U hs (B a) (hB a) T _ hT
    convert h using 1
    funext i
    have hc (j : Fin L.length) : primitiveListCovariance ιs U D B a (L.get j) = 0 := by
      have hh := slot_degree_le_total D L tag enum j
      unfold primitiveListCovariance
      rw [dite_eq_right (by omega)]
    simp only [hc, zero_smul, Finset.sum_const_zero, add_zero]
    unfold T
    rw [chaosL2_append_eq_canonicalFresh tag _ (fun j => D (L.get j)) enum,
      canonicalListWick_cons D (fun b => ((B b).val i).val.ofLp) a L]
  · obtain ⟨q,hq⟩ : ∃ q, e=q+D a := ⟨e-D a,by omega⟩
    subst e
    have h := canonical_primitive_wick_step_limit ιs U (hD a) tag (fun j => D (L.get j)) enum
      (B a) (hB a) (fun j => B (L.get j)) (fun j => hB (L.get j))
    convert h using 1
    funext i
    rw [primitiveListMatchedSum ιs U D B a L tag enum i]
    rw [canonicalListWick_cons D (fun b => ((B b).val i).val.ofLp) a L]

#print axioms primitiveList_wick_step_layout
#print axioms primitiveListMatchedSum
end Green17.SymmetricChaos
