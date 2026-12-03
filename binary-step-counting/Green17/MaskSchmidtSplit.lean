module
public import Green17.OptimalWordRank
public import Green17.SchmidtSwapBoost

/-! Transport a certified word Schmidt truncation to disjoint sum
coordinates, and rescale coefficients with the target. -/
public section
open scoped BigOperators
namespace Green17
open Classical

@[expose] def maskSumEquiv {I : Type*} [DecidableEq I] (m : Finset I) :
    {i : I // i ∉ m} ⊕ ↥m ≃ I :=
  (Equiv.sumComm _ _).trans (Equiv.sumCompl (· ∈ m))

@[simp] theorem maskSumEquiv_inl {I : Type*} [DecidableEq I] (m : Finset I)
    (i : {i : I // i ∉ m}) : maskSumEquiv m (.inl i) = i.val := rfl

@[simp] theorem maskSumEquiv_inr {I : Type*} [DecidableEq I] (m : Finset I)
    (i : ↥m) : maskSumEquiv m (.inr i) = i.val := rfl

theorem wordReindex_maskSumEquiv {I S : Type*} [DecidableEq I] (m : Finset I)
    (z : ({i : I // i ∉ m} ⊕ ↥m) → S) :
    wordReindex (maskSumEquiv m) z =
      (maskWords m).symm ((fun i => z (.inr i)),fun i => z (.inl i)) := by
  funext i
  by_cases h : i ∈ m
  · have he : (maskSumEquiv m).symm i = .inr ⟨i,h⟩ := by
      apply (maskSumEquiv m).injective
      simp
    simp [he,maskWords,h]
  · have he : (maskSumEquiv m).symm i = .inl ⟨i,h⟩ := by
      apply (maskSumEquiv m).injective
      simp
    simp [he,maskWords,h]

theorem wordSwapFourthNorm_reindex {I J S : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype S]
    (e : I ≃ J) (w : I → S → ℝ) (f : (I → S) → ℂ) :
    wordSwapFourthNorm (fun j => w (e.symm j)) (fun z => f ((wordReindex e).symm z)) =
      wordSwapFourthNorm w f := by
  unfold wordSwapFourthNorm
  rw [wordSwapEnergy_reindex]

theorem maskSchmidt_split_scale {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    (m : Finset I) (w : I → S → ℝ) (f g : (I → S) → ℂ) (r : ℕ) (k : ℝ) (hk : 0 < k)
    (h : IsTopMaskSchmidt m w f g r) :
    let E := maskSumEquiv m
    let W (i : {i : I // i ∉ m} ⊕ ↥m) := w (E i)
    let F (y : ({i : I // i ∉ m} ⊕ ↥m) → S) := (k:ℂ)*f (wordReindex E y)
    let G (y : ({i : I // i ∉ m} ⊕ ↥m) → S) := (k:ℂ)*g (wordReindex E y)
    ∃ (eig : ({i : I // i ∉ m} → S) → ℝ) (c : {i // 0 < eig i} → ℝ)
      (a : {i // 0 < eig i} → ({i : I // i ∉ m} → S) → ℂ)
      (b : {i // 0 < eig i} → (↥m → S) → ℂ)
      (T : Finset {i // 0 < eig i}),
      T.card ≤ r ∧ (∀ i, 0 < c i) ∧
      (∀ i j, finiteWeightedInner (outsideWeight m w) (a i) (a j) = if i=j then 1 else 0) ∧
      (∀ i j, finiteWeightedInner (maskWeight m w) (b i) (b j) = if i=j then 1 else 0) ∧
      (∀ x y, F (Sum.elim x y) = ∑ i, (c i:ℂ)*(a i x*b i y)) ∧
      (∀ z, G z = ∑ i : ↥T, (c i.val:ℂ)*a i.val (fun i => z (.inl i))*b i.val (fun i => z (.inr i))) ∧
      wordL2Energy W F = k^2 * wordL2Energy w f := by
  obtain ⟨eig,c,a,b,T,hT,hc,ha,hb,hF,_,hG⟩ := h
  refine ⟨eig,fun i => k*c i,a,b,T,hT,fun i => mul_pos hk (hc i),ha,hb,?_,?_,?_⟩
  · intro x y
    simp only [wordReindex_maskSumEquiv, Sum.elim_inr, Sum.elim_inl, hF, Finset.mul_sum,
      Complex.ofReal_mul, mul_assoc]
  · intro z
    dsimp only
    rw [wordReindex_maskSumEquiv, hG, Equiv.apply_symm_apply]
    unfold schmidtTruncation
    rw [Finset.sum_coe_sort T (fun i => ((k*c i : ℝ):ℂ)*a i (fun j => z (.inl j))*b i (fun j => z (.inr j)))]
    simp only [Finset.mul_sum, Complex.ofReal_mul,mul_assoc]
  · rw [wordL2Energy_scale]
    congr 1
    let e := maskSumEquiv m
    have hei (x : ({i : I // i ∉ m} ⊕ ↥m) → S) :
        (wordReindex (S := S) e.symm).symm x = wordReindex e x := by funext i; rfl
    simpa only [Equiv.symm_symm,hei] using (wordL2Energy_reindex e.symm w f)

end Green17
#print axioms Green17.maskSchmidt_split_scale
