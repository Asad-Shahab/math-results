module
public import Green17.AmbientWickDistance
public import Mathlib.Data.List.InsertIdx

public section
open MeasureTheory
open scoped BigOperators
namespace Green17.SymmetricChaos
open HermiteProduct

variable {J K : Type*}

@[expose] def wickTermsMap (f : J → K) (T : WickLinearCombination J) : WickLinearCombination K :=
  T.map fun (c,L) => (c,L.map f)

theorem covarianceWick_map (f : J → K) (C : K → K → ℝ) (z : K → ℝ) (L : List J) :
    covarianceWick C z (L.map f) = covarianceWick (fun a b => C (f a) (f b)) (z ∘ f) L := by
  match L with
  | [] => simp
  | a::L =>
    rw [List.map_cons,covarianceWick_cons,covarianceWick_cons,covarianceWick_map]
    congr 1
    let e : Fin (L.map f).length ≃ Fin L.length := finCongr (List.length_map _)
    apply Fintype.sum_equiv e
    intro j
    have hget : (L.map f).get j = f (L.get (e j)) := by simp [e]
    rw [hget, List.eraseIdx_map, covarianceWick_map]
    rfl
termination_by L.length
decreasing_by
  all_goals simp only [List.length_cons, List.length_eraseIdx]
  all_goals first | omega | (split <;> omega)

theorem wickLinearEval_map (f : J → K) (C : K → K → ℝ) (z : K → ℝ) (T : WickLinearCombination J) :
    wickLinearEval C z (wickTermsMap f T) =
      wickLinearEval (fun a b => C (f a) (f b)) (z ∘ f) T := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    rcases t with ⟨c,L⟩
    change c * covarianceWick C z (L.map f) + wickLinearEval C z (wickTermsMap f T) =
      c * covarianceWick _ _ L + _
    rw [covarianceWick_map,ih]
    rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem canonicalListWickL2_map (f : J → K) (D : K → ℕ)
    (A : ∀ k, (Fin (D k) → ι) → ℝ) (L : List J) :
    canonicalListWickL2 D A (L.map f) =
      canonicalListWickL2 (D ∘ f) (fun j => A (f j)) L := by
  unfold canonicalListWickL2
  rw [← canonicalWickL2_equiv_to (finCongr (List.length_map f))]
  let e : Fin (L.map f).length ≃ Fin L.length := finCongr (List.length_map f)
  have hget (j : Fin (L.map f).length) : (L.map f).get j = f (L.get (e j)) := by simp [e]
  exact canonicalWickL2_degrees_congr (fun j => congrArg D (hget j)) _ _
    (fun j => transportArray_label A (hget j))

variable {I : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]

theorem canonicalWickLinear_map (f : J → K) (D : K → ℕ)
    (B : ∀ k, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D k)))
    (i : I) (T : WickLinearCombination J) :
    canonicalWickLinear ιs D B i (wickTermsMap f T) =
      canonicalWickLinear ιs (D ∘ f) (fun j => B (f j)) i T := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    rcases t with ⟨c,L⟩
    change c • canonicalListWickL2 D (fun k => ((B k).val i).val.ofLp) (L.map f) +
        canonicalWickLinear ιs D B i (wickTermsMap f T) =
      c • canonicalListWickL2 (D ∘ f) (fun j => ((B (f j)).val i).val.ofLp) L +
        canonicalWickLinear ιs (D ∘ f) (fun j => B (f j)) i T
    rw [canonicalListWickL2_map,ih]

#print axioms canonicalWickLinear_map
#print axioms wickLinearEval_map
end Green17.SymmetricChaos
