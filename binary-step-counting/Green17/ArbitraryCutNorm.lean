module
public import Green17.LiteralLayoutRelocation
public import Green17.PrimitiveGradeFlatten

public section
open Filter Matrix WithLp
open scoped BigOperators Topology Matrix.Norms.L2Operator InnerProductSpace
namespace Green17.SymmetricChaos
open Green17.Flattening

/-- Every two-part cut may be moved to the standard ordered split. -/
@[expose] def cutOrder {X : Type*} (P : X → Prop) [DecidablePred P] {p r : ℕ}
    (e : Fin p ≃ {x // P x}) (f : Fin r ≃ {x // ¬P x}) : Fin (p+r) ≃ X :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr e f).trans (Equiv.sumCompl P))

@[simp] theorem cutOrder_inl {X : Type*} (P : X → Prop) [DecidablePred P] {p r : ℕ}
    (e : Fin p ≃ {x // P x}) (f : Fin r ≃ {x // ¬P x}) (i : Fin p) :
    cutOrder P e f (finSumFinEquiv (Sum.inl i : Fin p ⊕ Fin r)) = (e i).val := by
  simp [cutOrder, Equiv.sumCompl]

@[simp] theorem cutOrder_inr {X : Type*} (P : X → Prop) [DecidablePred P] {p r : ℕ}
    (e : Fin p ≃ {x // P x}) (f : Fin r ≃ {x // ¬P x}) (i : Fin r) :
    cutOrder P e f (finSumFinEquiv (Sum.inr i : Fin p ⊕ Fin r)) = (f i).val := by
  simp [cutOrder, Equiv.sumCompl]

theorem appendWord_cutOrder {X ι : Type*} (P : X → Prop) [DecidablePred P] {p r : ℕ}
    (e : Fin p ≃ {x // P x}) (f : Fin r ≃ {x // ¬P x})
    (u : {x // P x} → ι) (v : {x // ¬P x} → ι) :
    (appendWord (u ∘ e) (v ∘ f)) ∘ (cutOrder P e f).symm = (piCutEquiv P).symm (u,v) := by
  funext x
  obtain ⟨y,rfl⟩ := (cutOrder P e f).surjective x
  obtain ⟨z,rfl⟩ := (finSumFinEquiv (m := p) (n := r)).surjective y
  cases z with
  | inl i =>
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rw [cutOrder_inl]
    simp [appendWord, piCutEquiv, (e i).property]
  | inr i =>
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rw [cutOrder_inr]
    simp [appendWord, piCutEquiv, (f i).property]

@[expose] def arbitraryCutMatrix {X ι : Type*} (P : X → Prop) [DecidablePred P]
    (A : (X → ι) → ℝ) :
    Matrix ({x // P x} → ι) ({x // ¬P x} → ι) ℝ :=
  Matrix.of fun u v => A ((piCutEquiv P).symm (u,v))

theorem arbitraryCutMatrix_reindex {X ι : Type*} (P : X → Prop) [DecidablePred P]
    {p r : ℕ} (e : Fin p ≃ {x // P x}) (f : Fin r ≃ {x // ¬P x})
    (A : (X → ι) → ℝ) :
    arbitraryCutMatrix P A =
      reindexMatrix (Equiv.arrowCongr e.symm (Equiv.refl ι))
        (Equiv.arrowCongr f.symm (Equiv.refl ι))
        (flatten (p := p) (r := r) (fun z => A (z ∘ (cutOrder P e f).symm))) := by
  funext u v
  change A ((piCutEquiv P).symm (u,v)) =
    A ((appendWord (u ∘ e) (v ∘ f)) ∘ (cutOrder P e f).symm)
  rw [appendWord_cutOrder]

theorem arbitraryCutMatrix_norm {X ι : Type*} (P : X → Prop) [DecidablePred P]
    [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]
    {p r : ℕ} (e : Fin p ≃ {x // P x}) (f : Fin r ≃ {x // ¬P x})
    (A : (X → ι) → ℝ) :
    ‖arbitraryCutMatrix P A‖ =
      ‖flatten (p := p) (r := r) (fun z => A (z ∘ (cutOrder P e f).symm))‖ := by
  rw [arbitraryCutMatrix_reindex P e f A, opNorm_reindex]

theorem arbitraryCutMatrix_norm_of_symmetric {X ι : Type*} (P : X → Prop) [DecidablePred P]
    [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]
    {p r : ℕ} (e : Fin p ≃ {x // P x}) (f : Fin r ≃ {x // ¬P x})
    (g : Fin (p+r) ≃ X) (A : (Fin (p+r) → ι) → ℝ) (hA : Symmetric A) :
    ‖arbitraryCutMatrix P (fun z => A (z ∘ g))‖ = ‖flatten (p := p) (r := r) A‖ := by
  rw [arbitraryCutMatrix_norm P e f]
  have h : (fun z => A ((z ∘ (cutOrder P e f).symm) ∘ g)) = A := by
    funext z
    exact hA z (g.trans (cutOrder P e f).symm)
  rw [h]

/-- Primitivity controls every literal proper slot cut, not only cuts
which happen to be consecutive in the original slot order. -/
theorem primitive_tendsto_arbitraryCut
    {I X : Type*} [Fintype X] [DecidableEq X]
    (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
    (U : Ultrafilter I) (P : X → Prop) [DecidablePred P]
    {p r d : ℕ} (hp : 0 < p) (hr : 0 < r) (hd : p+r=d)
    (e : Fin p ≃ {x // P x}) (f : Fin r ≃ {x // ¬P x}) (g : Fin d ≃ X)
    (A : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) d))
    (hA : HilbertUltra.familyClass _ U A ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U d))ᗮ) :
    Tendsto (fun i => ‖arbitraryCutMatrix P (fun z => (A.val i).val.ofLp (z ∘ g))‖)
      (U : Filter I) (𝓝 0) := by
  subst d
  have hn := primitive_grade_tendsto_flatten_zero ιs U hp hr A hA
  convert hn using 1
  funext i
  exact arbitraryCutMatrix_norm_of_symmetric P e f g (A.val i).val.ofLp (A.val i).property

/-- Literal middle matrices coming from a proper cut of an incoming primitive
satisfy the unmatched-overlap smallness hypothesis. -/
theorem primitive_tendsto_middleBlock
    {I : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
    (U : Ultrafilter I) {q d : ℕ} (P : Fin (q+d) → Prop) [DecidablePred P]
    (ha : ∃ i : Fin d, suffixPred P i) (hb : ∃ i : Fin d, ¬suffixPred P i)
    (A : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) d))
    (hA : HilbertUltra.familyClass _ U A ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U d))ᗮ) :
    Tendsto (fun i => ‖middleBlockMatrix P (A.val i).val.ofLp‖) (U : Filter I) (𝓝 0) := by
  let Q : Fin d → Prop := suffixPred P
  let p := Fintype.card {x : Fin d // Q x}
  let r := Fintype.card {x : Fin d // ¬Q x}
  have hp : 0 < p := Fintype.card_pos_iff.mpr (by rcases ha with ⟨a,ha⟩; exact ⟨⟨a,ha⟩⟩)
  have hr : 0 < r := Fintype.card_pos_iff.mpr (by rcases hb with ⟨b,hb⟩; exact ⟨⟨b,hb⟩⟩)
  have hd : p + r = d := by
    have h := Fintype.card_congr (Equiv.sumCompl Q)
    simpa [p,r,Fintype.card_sum] using h
  let e : Fin p ≃ {x // Q x} := Fintype.equivOfCardEq (Fintype.card_fin p)
  let f : Fin r ≃ {x // ¬Q x} := Fintype.equivOfCardEq (Fintype.card_fin r)
  have hn := primitive_tendsto_arbitraryCut ιs U Q hp hr hd e f (Equiv.refl _) A hA
  convert hn using 1
  funext i
  rfl

#print axioms primitive_tendsto_arbitraryCut
#print axioms primitive_tendsto_middleBlock
#print axioms arbitraryCutMatrix_norm_of_symmetric
end Green17.SymmetricChaos
