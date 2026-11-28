module

public import Green17.Finite
public import Mathlib.Data.Finset.Prod

public section

open Filter
namespace Green17

/-- A union bound gives an explicit estimate for the count including zero steps. -/
theorem diagonalIncluded_union_bound {n : ℕ} (A : Finset (F3 n)) :
    (6 : ℝ) ^ n ≤ (numRestrictedAPsWithDiagonal A : ℝ) +
      3 * ((3 : ℝ) ^ n - (A.card : ℝ)) * (2 : ℝ) ^ n := by
  classical
  let V := F3 n × (Fin n → Bool)
  let bad : Finset V := Aᶜ ×ˢ Finset.univ
  let shift (k : ℕ) : V ↪ V :=
    ⟨fun p => (p.1 - k • binaryStep n p.2, p.2), by
      rintro ⟨x, b⟩ ⟨y, b'⟩ hp
      have hb : b = b' := congrArg Prod.snd hp
      subst b'
      exact Prod.ext (sub_left_inj.mp (congrArg Prod.fst hp)) rfl⟩
  let P : V → Prop :=
    fun p => p.1 ∈ A ∧ p.1 + binaryStep n p.2 ∈ A ∧ p.1 + 2 • binaryStep n p.2 ∈ A
  let good := Finset.univ.filter P
  have hgood : numRestrictedAPsWithDiagonal A = good.card := by
    rw [numRestrictedAPsWithDiagonal_eq_card_binary, Nat.card_eq_fintype_card]
    exact Fintype.card_subtype P
  have hcover : goodᶜ ⊆ (bad ∪ bad.map (shift 1)) ∪ bad.map (shift 2) := by
    rintro ⟨x,b⟩ hp
    have hp' : ¬ (x ∈ A ∧ x + binaryStep n b ∈ A ∧ x + 2 • binaryStep n b ∈ A) := by
      simpa [good, P] using hp
    by_cases h0 : x ∈ A
    · by_cases h1 : x + binaryStep n b ∈ A
      · have h2 : x + 2 • binaryStep n b ∉ A := fun hh => hp' ⟨h0, h1, hh⟩
        apply Finset.mem_union_right
        refine Finset.mem_map.mpr ⟨(x + 2 • binaryStep n b, b), ?_, ?_⟩
        · exact Finset.mem_product.mpr ⟨Finset.mem_compl.mpr h2, Finset.mem_univ _⟩
        · change (x + 2 • binaryStep n b - 2 • binaryStep n b, b) = (x, b)
          simp
      · apply Finset.mem_union_left
        apply Finset.mem_union_right
        refine Finset.mem_map.mpr ⟨(x + binaryStep n b, b), ?_, ?_⟩
        · exact Finset.mem_product.mpr ⟨Finset.mem_compl.mpr h1, Finset.mem_univ _⟩
        · change (x + binaryStep n b - 1 • binaryStep n b, b) = (x, b)
          simp
    · apply Finset.mem_union_left
      apply Finset.mem_union_left
      exact Finset.mem_product.mpr ⟨Finset.mem_compl.mpr h0, Finset.mem_univ _⟩
  have hu := (Finset.card_le_card hcover).trans
    (Finset.card_union_le (bad ∪ bad.map (shift 1)) (bad.map (shift 2)))
  have hu' := Finset.card_union_le bad (bad.map (shift 1))
  simp only [Finset.card_map] at hu hu'
  have hsum := Finset.card_add_card_compl good
  rw [binary_point_step_card n] at hsum
  have htotal : 6 ^ n ≤ good.card + 3 * bad.card := by omega
  have hbad : bad.card = (3 ^ n - A.card) * 2 ^ n := by
    change (Aᶜ ×ˢ (Finset.univ : Finset (Fin n → Bool))).card = _
    rw [Finset.card_product, Finset.card_compl, vector_card, Finset.card_univ]
    simp
  have hcard : A.card ≤ 3 ^ n := by rw [← vector_card n]; exact Finset.card_le_univ A
  rw [← hgood, hbad, ← mul_assoc] at htotal
  exact_mod_cast htotal

/-- Green 17(ii) holds for every fixed density strictly above 2/3, by a union
bound alone. The smaller-density case is not addressed here. -/
theorem highDensity_counting (α : ℝ) (hα : 2 / 3 < α) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ A : Finset (F3 n),
      α * 3 ^ n ≤ (A.card : ℝ) → c * 6 ^ n ≤ (numRestrictedAPs A : ℝ) := by
  let c := 3 * α - 2
  have hc : 0 < c := by
    dsimp [c]
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / c)
  refine ⟨c / 2, div_pos hc (by norm_num), eventually_atTop.2 ⟨N, ?_⟩⟩
  intro n hn A hd
  have hnp : (n : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have h2 : 2 / c < (2 : ℝ) ^ n := hN.trans_le ((Nat.cast_le.mpr hn).trans hnp)
  have hcz : (2 : ℝ) ≤ (2 : ℝ) ^ n * c := ((div_lt_iff₀ hc).mp h2).le
  have hc1 : (1 : ℝ) ≤ (c / 2) * (2 : ℝ) ^ n := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    simpa [mul_comm] using hcz
  have hd2 := mul_le_mul_of_nonneg_right hd (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n)
  have hn6 : (6 : ℝ) ^ n = 3 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  have hsmall : (3 : ℝ)^n ≤ (c / 2) * (6 : ℝ)^n := by
    rw [hn6]
    calc
      (3 : ℝ)^n = 1 * (3 : ℝ)^n := (one_mul _).symm
      _ ≤ (c / 2 * 2^n) * 3^n := mul_le_mul_of_nonneg_right hc1 (by positivity)
      _ = c / 2 * (3^n * 2^n) := by ac_rfl
  have hcard : (A.card : ℝ) ≤ (3 : ℝ)^n := by
    exact_mod_cast (show A.card ≤ 3 ^ n by
      rw [← vector_card n]; exact Finset.card_le_univ A)
  have hU := diagonalIncluded_union_bound A
  have hall : c * (6 : ℝ)^n ≤ (numRestrictedAPsWithDiagonal A : ℝ) := by
    rw [hn6] at hU ⊢
    dsimp [c]
    nlinarith
  rw [numRestrictedAPsWithDiagonal_eq, Nat.cast_add] at hall
  have hsum : c / 2 * (6 : ℝ)^n + c / 2 * (6 : ℝ)^n = c * (6 : ℝ)^n := by
    rw [← add_mul, add_halves]
  apply le_of_add_le_add_right (b := (c / 2) * (6 : ℝ)^n)
  rw [hsum]
  exact hall.trans (add_le_add (le_refl _) (hcard.trans hsmall))

end Green17
