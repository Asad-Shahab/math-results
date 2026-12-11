module
public import Green17.InjectiveGaussianWord
public import Green17.UniformGradedChaos

public section
open MeasureTheory Filter
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct

variable {S : Type*} [Fintype S] [DecidableEq S]

@[expose] def siteModeDegree (w : S → Fin 3) : ℕ := Fintype.card {s // w s ≠ 0}
@[expose] def siteModeComponent (j : Fin 3) : Fin 2 :=
  ⟨j.val - 1, by omega⟩

@[expose] def siteGaussianMode (w : S → Fin 3) (x : S × Fin 2 → ℝ) : ℝ :=
  ∏ s, if w s = 0 then 1 else x (s,siteModeComponent (w s))

@[expose] noncomputable def siteGaussianWord (w : S → Fin 3) : Fin (siteModeDegree w) ↪ S × Fin 2 := by
  let e := (Fintype.equivFin {s // w s ≠ 0}).symm
  refine ⟨fun j => ((e j).val,siteModeComponent (w (e j).val)),?_⟩
  intro a b h
  exact e.injective (Subtype.ext (congrArg Prod.fst h))

theorem siteGaussianMode_word (w : S → Fin 3) (x : S × Fin 2 → ℝ) :
    siteGaussianMode w x = ∏ j, x (siteGaussianWord w j) := by
  classical
  unfold siteGaussianMode siteGaussianWord
  calc
    _ = ∏ s ∈ Finset.univ.filter (fun s => w s ≠ 0), x (s,siteModeComponent (w s)) := by
      rw [Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro s _
      by_cases h : w s = 0 <;> simp [h]
    _ = ∏ s : {s // w s ≠ 0}, x (s.val,siteModeComponent (w s.val)) := by
      symm
      rw [Finset.prod_subtype (p := fun s => w s ≠ 0) (Finset.univ.filter (fun s => w s ≠ 0)) (by simp)]
    _ = _ := Fintype.prod_equiv (Fintype.equivFin {s // w s ≠ 0}) _ _ (fun j => by
      let e := Fintype.equivFin {s // w s ≠ 0}
      change x (j.val,siteModeComponent (w j.val)) =
        x ((e.symm (e j)).val,siteModeComponent (w (e.symm (e j)).val))
      rw [e.symm_apply_apply])

@[expose] noncomputable def siteGaussianModeArray (w : S → Fin 3) :
    (Fin (siteModeDegree w) → S × Fin 2) → ℝ :=
  Pi.single (siteGaussianWord w : Fin (siteModeDegree w) → S × Fin 2) 1

theorem siteGaussianModeArray_ae (w : S → Fin 3) :
    ((chaosL2 (siteGaussianModeArray w) : (S × Fin 2 → ℝ) →₂[std (S × Fin 2)] ℝ) :
        (S × Fin 2 → ℝ) → ℝ) =ᵐ[std (S × Fin 2)] siteGaussianMode w := by
  filter_upwards [chaosL2_coefficients_ae (siteGaussianModeArray w)] with x hx
  rw [hx,siteGaussianModeArray,singleArray_chaos_injective_word,siteGaussianMode_word]

variable {I : Type*} (S' : I → Type*) [∀ i, Fintype (S' i)] [∀ i, DecidableEq (S' i)]

@[expose] noncomputable def siteGaussianPolynomialL2
    (d : ℕ) (c : ∀ i, (S' i → Fin 3) → ℝ) (i : I) :
    (S' i × Fin 2 → ℝ) →₂[std (S' i × Fin 2)] ℝ :=
  ∑ w : {w : S' i → Fin 3 // siteModeDegree w ≤ d},
    c i w.val • chaosL2 (siteGaussianModeArray w.val)

/-- A bounded-degree multilinear coefficient polynomial on each changing
physical complement lies in exactly the allowed finite Gaussian grades. -/
theorem siteGaussianPolynomial_uniformlyGraded
    (d : ℕ) (c : ∀ i, (S' i → Fin 3) → ℝ) :
    UniformlyGraded (fun i => S' i × Fin 2) (siteGaussianPolynomialL2 S' d c) := by
  let J (i : I) := {w : S' i → Fin 3 // siteModeDegree w ≤ d}
  let g (i : I) (w : J i) := siteModeDegree w.val
  let A (i : I) (w : J i) := c i w.val • siteGaussianModeArray w.val
  refine ⟨d+1,fun i => gradedCollectArray (g i) (A i),
    fun i => symmetric_gradedCollectArray (g i) (A i),?_⟩
  intro i
  rw [gradedCollectArray_eval (g i) (A i) (fun w => Nat.lt_succ_of_le w.property)]
  simp only [A,chaosL2_smul_array,siteGaussianPolynomialL2]
  rfl

#print axioms siteGaussianModeArray_ae
#print axioms siteGaussianPolynomial_uniformlyGraded
end Green17.PhaseHaar
