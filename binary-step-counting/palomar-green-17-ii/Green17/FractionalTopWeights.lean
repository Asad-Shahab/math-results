module
public import Green17.MaskPeel

/-! Finite top-r selection and the fractional trace inequality. -/
public section
open scoped BigOperators
namespace Green17

/-- Select exactly r of the largest weights, with arbitrary tie breaking. -/
theorem exists_top_weight_subset {K : Type*} [DecidableEq K]
    (w : K → ℝ) (S : Finset K) (r : ℕ) (hr : r ≤ S.card) :
    ∃ T ⊆ S, T.card = r ∧
      ∀ i ∈ T, ∀ j ∈ S, j ∉ T → w j ≤ w i := by
  induction r generalizing S with
  | zero =>
      refine ⟨∅,Finset.empty_subset _,rfl,?_⟩
      simp
  | succ r ih =>
      have hS : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image S w hS
      have hcard : r ≤ (S.erase k).card := by
        rw [Finset.card_erase_of_mem hk]
        omega
      obtain ⟨T,hT,hTcard,hordered⟩ := ih (S.erase k) hcard
      have hkT : k ∉ T := fun h => (Finset.mem_erase.mp (hT h)).1 rfl
      refine ⟨insert k T, Finset.insert_subset hk (fun i hi => (Finset.mem_erase.mp (hT hi)).2),
        ?_,?_⟩
      · rw [Finset.card_insert_of_notMem hkT, hTcard]
      · intro i hi j hj hjT
        rcases Finset.mem_insert.mp hi with he | hi
        · subst i
          exact hmax j hj
        · have hjk : j ≠ k := fun he => hjT (Finset.mem_insert.mpr (Or.inl he))
          exact hordered i hi j (Finset.mem_erase.mpr ⟨hjk,hj⟩)
            (fun h => hjT (Finset.mem_insert.mpr (Or.inr h)))

/-- Fractional rank mass cannot capture more eigenvalue weight than the top
equally-large discrete set. -/
theorem fractional_weight_le_top_subset {K : Type*} [Fintype K] [DecidableEq K]
    (w p : K → ℝ) (T : Finset K)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hpSum : (∑ i, p i) ≤ T.card)
    (hT : ∀ i ∈ T, ∀ j ∉ T, w j ≤ w i) :
    (∑ i, w i * p i) ≤ ∑ i ∈ T, w i := by
  rcases T.eq_empty_or_nonempty with hT₀ | hT₀
  · subst T
    simp only [Finset.card_empty, Nat.cast_zero, Finset.sum_empty] at hpSum ⊢
    have hi (i : K) : p i = 0 :=
      le_antisymm ((Finset.single_le_sum (fun j _ => (hp j).1) (Finset.mem_univ i)).trans hpSum) (hp i).1
    simp [hi]
  · obtain ⟨a,ha,hmin⟩ := Finset.exists_min_image T w hT₀
    let m := w a
    have hm : 0 ≤ m := hw a
    have hone (i : K) :
        w i * p i ≤ m * p i + if i ∈ T then w i - m else 0 := by
      by_cases hi : i ∈ T
      · have hdiff : 0 ≤ w i - m := sub_nonneg.mpr (hmin i hi)
        have H := mul_le_of_le_one_right hdiff (hp i).2
        simp only [hi, ite_true]
        linarith
      · have H := mul_le_mul_of_nonneg_right (hT a ha i hi) (hp i).1
        simpa [hi, m] using H
    have hsum : (∑ i : K, if i ∈ T then w i - m else 0) = ∑ i ∈ T, (w i-m) := by
      rw [← Finset.sum_filter]
      simp
    calc
      _ ≤ ∑ i, (m*p i + if i ∈ T then w i-m else 0) :=
        Finset.sum_le_sum fun i _ => hone i
      _ = m*(∑ i,p i) + ∑ i ∈ T, (w i-m) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
      _ ≤ m*T.card + ∑ i ∈ T, (w i-m) :=
        add_le_add (mul_le_mul_of_nonneg_left hpSum hm) (le_refl _)
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        ring

/-- A top subset of size min(r, dimension) also dominates fractions when
the rank bound r exceeds the number of available components. -/
theorem fractional_weight_top_rank {K : Type*} [Fintype K] [DecidableEq K]
    (w : K → ℝ) (r : ℕ) (hw : ∀ i, 0 ≤ w i) :
    ∃ T : Finset K, T.card = min r (Fintype.card K) ∧
      ∀ p : K → ℝ, (∀ i, 0 ≤ p i ∧ p i ≤ 1) → (∑ i, p i) ≤ r →
        (∑ i, w i * p i) ≤ ∑ i ∈ T, w i := by
  let N := Fintype.card K
  obtain ⟨T,_,hcard,htop⟩ := exists_top_weight_subset w Finset.univ (min r N)
    (by simpa only [Finset.card_univ] using (min_le_right r N))
  refine ⟨T,hcard,?_⟩
  intro p hp hsum
  apply fractional_weight_le_top_subset w p T hw hp _ (fun i hi j hj => htop i hi j (Finset.mem_univ j) hj)
  rw [hcard, Nat.cast_min]
  apply le_min hsum
  calc
    _ ≤ ∑ _ : K, (1:ℝ) := Finset.sum_le_sum fun i _ => (hp i).2
    _ = _ := by simp [N]

end Green17
