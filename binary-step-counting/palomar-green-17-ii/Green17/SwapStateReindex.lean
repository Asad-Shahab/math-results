module
public import Green17.HalfActionSwapStep

/-! All properties of an update survive the change from a nested active
coordinate subtype to the equivalent surviving ambient coordinate type. -/
public section
open scoped BigOperators
namespace Green17

theorem mem_equiv_finsetCongr_iff {I J : Type*} [DecidableEq I] [DecidableEq J]
    (e : I ≃ J) (m : Finset I) (j : J) :
    j ∈ e.finsetCongr m ↔ e.symm j ∈ m := by
  rw [Equiv.finsetCongr_apply, Finset.mem_map]
  constructor
  · rintro ⟨i,hi,rfl⟩
    simpa using hi
  · intro h
    exact ⟨e.symm j,h,e.apply_symm_apply j⟩

theorem maskRankLE_reindex {I J S : Type*} [DecidableEq I] [DecidableEq J]
    (e : I ≃ J) (m : Finset I) (r : ℕ) (f : (I → S) → ℂ)
    (hf : MaskRankLE r m f) :
    MaskRankLE r (e.finsetCongr m) (fun x => f ((wordReindex e).symm x)) := by
  obtain ⟨d,hd,a,b,h⟩ := hf
  let eL (i : ↥m) : ↥(e.finsetCongr m) :=
    ⟨e i.val, (mem_equiv_finsetCongr_iff e m _).2 (by simpa using i.property)⟩
  let eR (i : {i : I // i ∉ m}) : {j : J // j ∉ e.finsetCongr m} :=
    ⟨e i.val, fun hj => i.property (by simpa using (mem_equiv_finsetCongr_iff e m _).1 hj)⟩
  refine ⟨d,hd,fun k x => a k (fun i => x (eL i)),fun k x => b k (fun i => x (eR i)),?_⟩
  intro x
  exact h ((wordReindex e).symm x)

theorem swapResidualPotential_reindex {I J S : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Fintype S] (e : I ≃ J) (w : I → S → ℝ)
    (f G : (I → S) → ℂ) (C : ℝ) :
    swapResidualPotential (fun j => w (e.symm j))
      (fun x => f ((wordReindex e).symm x)) (fun x => G ((wordReindex e).symm x)) C =
      swapResidualPotential w f G C := by
  unfold swapResidualPotential
  rw [wordSwapEnergy_reindex, wordL2Energy_reindex e w (fun x => f x-G x),
    wordL2Energy_reindex]

end Green17
#print axioms Green17.maskRankLE_reindex
#print axioms Green17.swapResidualPotential_reindex
