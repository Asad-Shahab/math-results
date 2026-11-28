module
public import Green17.PrimitiveGaussianReference
public import Green17.UniformGradedChaos

public section
open MeasureTheory WithLp
open scoped BigOperators
namespace Green17.SymmetricChaos
open Green17.HermiteProduct

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}

theorem multiplicity_injective_word (w : Fin d ↪ ι) (a : ι) :
    multiplicity (w : Fin d → ι) a = if a ∈ Set.range w then 1 else 0 := by
  classical
  by_cases h : a ∈ Set.range w
  · obtain ⟨i,rfl⟩ := h
    have he : w i ∈ Set.range w := ⟨i,rfl⟩
    rw [if_pos he]
    unfold multiplicity
    letI : Unique {j : Fin d // w j = w i} :=
      ⟨⟨i,rfl⟩,fun j => Subtype.ext (w.injective j.property)⟩
    exact Fintype.card_unique
  · rw [if_neg h]
    unfold multiplicity
    letI : IsEmpty {j : Fin d // w j = a} := ⟨fun j => h ⟨j.val,j.property⟩⟩
    exact Fintype.card_eq_zero

/-- Different physical slots contribute at most one linear score per
Gaussian coordinate, so the Hermite word is literally the ordinary product. -/
theorem raw_injective_word (w : Fin d ↪ ι) (x : ι → ℝ) :
    raw (multiplicity (w : Fin d → ι)) x = ∏ i, x (w i) := by
  classical
  unfold raw
  have he (a : ι) : HermiteGaussian.H (multiplicity (w : Fin d → ι) a) (x a) =
      if a ∈ Set.range w then x a else 1 := by
    rw [multiplicity_injective_word]
    split_ifs <;> simp [HermiteGaussian.H,Polynomial.hermite_one,Polynomial.hermite_zero]
  simp_rw [he]
  rw [← Finset.prod_filter]
  have hu : Finset.univ.filter (· ∈ Set.range w) = (Finset.univ : Finset (Fin d)).map w := by
    ext a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map,Set.mem_range]
  rw [hu,Finset.prod_map]

theorem singleArray_chaos_injective_word (w : Fin d ↪ ι) (x : ι → ℝ) :
    chaos (Pi.single (w : Fin d → ι) (1 : ℝ)) x = ∏ i, x (w i) := by
  classical
  unfold chaos
  have h (j : Fin d → ι) : (Pi.single (w : Fin d → ι) (1:ℝ) : (Fin d → ι) → ℝ) j =
      if j = (w : Fin d → ι) then 1 else 0 := by
    rw [Pi.single_apply]
  simp_rw [h]
  rw [Finset.sum_eq_single (w : Fin d → ι)]
  · simp [raw_injective_word]
  · intro j _ hj
    simp [hj]
  · simp

#print axioms singleArray_chaos_injective_word
end Green17.SymmetricChaos
