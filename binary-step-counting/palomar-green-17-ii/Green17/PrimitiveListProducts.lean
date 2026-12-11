module
public import Green17.PrimitiveListStep
public import Green17.UniformGradedProduct

public section
open MeasureTheory Filter WithLp
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos
open HermiteProduct

variable {I J : Type*}
variable (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]

theorem canonicalListWick_nil_ae (D : J → ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι]
    (A : ∀ j, (Fin (D j) → ι) → ℝ) :
    (canonicalListWickL2 D A [] : (ι → ℝ) → ℝ) =ᵐ[std ι] fun _ => 1 := by
  let E : Fin (List.length ([] : List J)) → ℕ := fun i => D (([] : List J).get i)
  letI : IsEmpty (Σ j : Fin (List.length ([] : List J)), Fin (E j)) := ⟨fun j => Fin.elim0 j.1⟩
  have he : WickTotalSlots E = 0 := Fintype.card_eq_zero
  have hword : canonicalWickArray E (fun i => A (([] : List J).get i)) =
      fun _ => (1:ℝ) := by
    funext w
    simp [canonicalWickArray,literalTensorOfArrays,labeledTensor]
  have ha : (fun _ : Fin (WickTotalSlots E) → ι => (1:ℝ)) =
      transportArray he.symm (fun _ : Fin 0 → ι => (1:ℝ)) := by
    funext w
    rw [transportArray_apply_word]
  change (chaosL2 (canonicalWickArray E (fun i => A (([] : List J).get i))) : (ι → ℝ) → ℝ)
    =ᵐ[std ι] fun _ => 1
  rw [hword,ha,chaosL2_transport_array]
  exact chaosL2_zero_const 1

@[expose] noncomputable def primitiveListProduct (D : J → ℕ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (a : J) (L : List J) (i : I) : (ιs i → ℝ) →₂[std (ιs i)] ℝ :=
  let E := fun j : Fin L.length => D (L.get j)
  let P := canonicalWickArray E (fun j => ((B (L.get j)).val i).val.ofLp)
  ∑ r : Fin (min (D a) (WickTotalSlots E) + 1),
    productTermL2 ((B a).val i).val.ofLp (symmetrize P) r

theorem primitiveListProduct_ae (D : J → ℕ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (a : J) (L : List J) (i : I) :
    (primitiveListProduct ιs D B a L i : (ιs i → ℝ) → ℝ) =ᵐ[std (ιs i)]
      fun x => (canonicalListWickL2 D (fun j => ((B j).val i).val.ofLp) L : (ιs i → ℝ) → ℝ) x *
        (chaosL2 ((B a).val i).val.ofLp : (ιs i → ℝ) → ℝ) x := by
  let E := fun j : Fin L.length => D (L.get j)
  let P := canonicalWickArray E (fun j => ((B (L.get j)).val i).val.ofLp)
  have h := productL2_ae ((B a).val i).property (symmetric_symmetrize P)
  refine h.trans ?_
  filter_upwards [chaosL2_coefficients_ae ((B a).val i).val.ofLp,
    chaosL2_coefficients_ae P] with x ha hp
  change chaos ((B a).val i).val.ofLp x * chaos (symmetrize P) x =
    (chaosL2 P : (ιs i → ℝ) → ℝ) x * (chaosL2 ((B a).val i).val.ofLp : (ιs i → ℝ) → ℝ) x
  rw [ha,hp,chaos_symmetrize,mul_comm]

theorem primitiveListProduct_step (U : Ultrafilter I) (D : J → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (a : J) (L : List J) :
    let f := fun i j => ((B j).val i).val.ofLp
    Tendsto (fun i => ‖primitiveListProduct ιs D B a L i -
      (canonicalListWickL2 D (f i) (a::L) +
        ∑ j : Fin L.length, primitiveListCovariance ιs U D B a (L.get j) •
          canonicalListWickL2 D (f i) (L.eraseIdx j.val))‖) (U : Filter I) (𝓝 0) :=
  primitiveList_wick_step_layout ιs U D hD B hB a L
    (canonicalWickTag (fun j : Fin L.length => D (L.get j)))
    (canonicalWickFiber (fun j : Fin L.length => D (L.get j)))

#print axioms primitiveListProduct_step
end Green17.SymmetricChaos
