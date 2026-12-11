module
public import Green17.WeightedEckartYoung
public import Green17.MaskRankBound

/-! Weighted optimal truncation on an actual word partition. -/
public section
open scoped BigOperators
namespace Green17

open Classical

/-- A certified truncation of one weighted Schmidt decomposition on the
original word partition. The left factors use outside coordinates,
and the right factors use the coordinates in the named mask. -/
@[expose] def IsTopMaskSchmidt {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    (m : Finset I) (w : I → S → ℝ) (f G : (I → S) → ℂ) (r : ℕ) : Prop :=
  ∃ (eig : ({i : I // i ∉ m} → S) → ℝ)
    (c : {k // 0 < eig k} → ℝ)
    (a : {k // 0 < eig k} → ({i : I // i ∉ m} → S) → ℂ)
    (b : {k // 0 < eig k} → (↥m → S) → ℂ)
    (T : Finset {k // 0 < eig k}),
    T.card ≤ r ∧ (∀ i, 0 < c i) ∧
    (∀ i j, finiteWeightedInner (outsideWeight m w) (a i) (a j) = if i = j then 1 else 0) ∧
    (∀ i j, finiteWeightedInner (maskWeight m w) (b i) (b j) = if i = j then 1 else 0) ∧
    (∀ x y, f ((maskWords m).symm (y,x)) = ∑ i, (c i : ℂ) * (a i x * b i y)) ∧
    (∀ i ∈ T, ∀ j ∉ T, c j^2 ≤ c i^2) ∧
    (∀ z, G z = schmidtTruncation T a b c (maskWords m z).2 (maskWords m z).1)

/-- Maximum-r allowed separated sums admit one optimal word approximant. -/
theorem optimalMaskRank_certified {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    (m : Finset I) (w : I → S → ℝ) (f : (I → S) → ℂ) (hw : ∀ i a, 0 < w i a) (r : ℕ) :
    ∃ G : (I → S) → ℂ, IsTopMaskSchmidt m w f G r ∧ MaskRankLE r m G ∧
      (∀ H, MaskRankLE r m H →
        wordL2Energy w (fun x => f x - G x) ≤ wordL2Energy w (fun x => f x - H x)) ∧
      wordL2Energy w (fun x => f x-G x) ≤ wordL2Energy w f := by
  classical
  let u := outsideWeight m w
  let v := maskWeight m w
  let F := Function.swap (splitFn m f)
  obtain ⟨eig,c,a,b,T,hT,hc,ha,hb,hF,hord,hopt⟩ :=
    weightedEckartYoung u v (fun _ => Finset.prod_pos fun i _ => hw i.1 _)
      (fun _ => Finset.prod_pos fun i _ => hw i.1 _) F r
  let K := {j : ({i : I // i ∉ m} → S) // 0 < eig j}
  let G (x : I → S) := schmidtTruncation T a b c (maskWords m x).2 (maskWords m x).1
  have hg : MaskRankLE r m G := by
    have hs : MaskRank (K := ↥T) m G := by
      refine ⟨fun j x => (c j.1 : ℂ) * b j.1 x,fun j y => a j.1 y,?_⟩
      intro x
      unfold G schmidtTruncation
      dsimp only
      rw [Finset.sum_coe_sort T (fun j => (c j : ℂ) * b j (maskWords m x).1 * a j (maskWords m x).2)]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hcard : Fintype.card (↥T) = T.card := Fintype.card_coe _
    exact ⟨Fintype.card (↥T),hcard.le.trans hT,maskRank_index_equiv (Fintype.equivFin ↥T) _ _ hs⟩
  have hsplit (H : (I → S) → ℂ) :
      Function.swap (splitFn m (fun x => f x-H x)) =
        fun x y => F x y-H ((maskWords m).symm (y,x)) := rfl
  have hgoal (H : (I → S) → ℂ) (hH : MaskRankLE r m H) :
      wordL2Energy w (fun x => f x-G x) ≤ wordL2Energy w (fun x => f x-H x) := by
    obtain ⟨d,hd,hD⟩ := hH
    obtain ⟨a',b',hH'⟩ := hD
    rw [wordL2Energy_mask_rectangle m w (fun x => f x-G x),
      wordL2Energy_mask_rectangle m w (fun x => f x-H x), hsplit G, hsplit H]
    have he (x : {i : I // i ∉ m} → S) (y : ↥m → S) :
        H ((maskWords m).symm (y,x)) = ∑ j : Fin d, b' j x * a' j y := by
      rw [hH', Equiv.apply_symm_apply]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hG' (x : {i : I // i ∉ m} → S) (y : ↥m → S) :
        G ((maskWords m).symm (y,x)) = schmidtTruncation T a b c x y := by
      unfold G
      rw [Equiv.apply_symm_apply]
    simp_rw [he,hG']
    exact hopt (R := Fin d) (by simpa only [Fintype.card_fin] using hd) b' a'
  have hcert : IsTopMaskSchmidt m w f G r :=
    ⟨eig,c,a,b,T,hT,hc,
      (fun i j => by by_cases he : i = j <;> simpa [he] using ha i j),
      (fun i j => by by_cases he : i = j <;> simpa [he] using hb i j),
      hF,hord,fun _ => rfl⟩
  exact ⟨G,hcert,hg,hgoal,by simpa only [sub_zero] using hgoal (fun _ => 0) (maskRankLE_zero r m)⟩

theorem optimalMaskRank {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    (m : Finset I) (w : I → S → ℝ) (f : (I → S) → ℂ) (hw : ∀ i a, 0 < w i a) (r : ℕ) :
    ∃ G : (I → S) → ℂ, MaskRankLE r m G ∧
      (∀ H, MaskRankLE r m H →
        wordL2Energy w (fun x => f x - G x) ≤ wordL2Energy w (fun x => f x - H x)) ∧
      wordL2Energy w (fun x => f x-G x) ≤ wordL2Energy w f := by
  obtain ⟨G,_,hG⟩ := optimalMaskRank_certified m w f hw r
  exact ⟨G,hG⟩

end Green17


#print axioms Green17.optimalMaskRank_certified
