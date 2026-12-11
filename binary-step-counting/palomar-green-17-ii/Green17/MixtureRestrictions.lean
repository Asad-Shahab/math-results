module
public import Green17.SymmetricSwapBound

/-! Exact normalized masks and fixed restrictions for a product mixture. -/
public section
open scoped BigOperators
namespace Green17

/-- Bernoulli mass of one specific mask, without a binomial multiplicity. -/
@[expose] noncomputable def mixtureMaskMass {I : Type*} [Fintype I] [DecidableEq I]
    (α : ℝ) (m : Finset I) : ℝ :=
  α ^ m.card * (1-α) ^ ((Finset.univ : Finset I) \ m).card

theorem mixtureMaskMass_nonneg {I : Type*} [Fintype I] [DecidableEq I]
    (α : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (m : Finset I) :
    0 ≤ mixtureMaskMass α m :=
  mul_nonneg (pow_nonneg hα₀ _) (pow_nonneg (sub_nonneg.mpr hα₁) _)

theorem all_masks_eq_powerset {I : Type*} [Fintype I] [DecidableEq I] :
    (Finset.univ : Finset (Finset I)) = (Finset.univ : Finset I).powerset := by
  ext s
  simp

theorem mixtureMaskMass_total {I : Type*} [Fintype I] [DecidableEq I] (α : ℝ) :
    (∑ m : Finset I, mixtureMaskMass α m) = 1 := by
  have h := Finset.prod_add (fun _ : I => α) (fun _ : I => 1-α) (Finset.univ : Finset I)
  have hα : α + (1-α) = 1 := by ring
  simp only [hα, Finset.prod_const_one, Finset.prod_const] at h
  rw [all_masks_eq_powerset]
  exact h.symm

theorem mixture_outsideWeight_eq {I A : Type*} [Fintype I] [DecidableEq I]
    (m : Finset I) (u : A → ℝ) (x : I → A) :
    (∏ i ∈ (Finset.univ : Finset I) \ m, u (x i)) =
      outsideWeight m (fun _ => u) (maskWords m x).2 := by
  exact Finset.prod_subtype _ (fun i => by simp) _

/-- Choose Bernoulli mask, fix the outside word, and sum the surviving
inside word: an exact decomposition of the full correlated expectation. -/
theorem product_mixture_restrict_exact {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    (v u w : A → ℝ) (α : ℝ) (hk : ∀ a, w a = α * v a + (1-α) * u a)
    (f : (I → A) → ℂ) :
    (∑ x : I → A, (∏ i, (w (x i) : ℂ)) * f x) =
      ∑ m : Finset I, (mixtureMaskMass α m : ℂ) *
        ∑ b : {i : I // i ∉ m} → A, (outsideWeight m (fun _ => u) b : ℂ) *
          ∑ a : ↥m → A, (maskWeight m (fun _ => v) a : ℂ) *
            f ((maskWords m).symm (a,b)) := by
  rw [product_mixture_expansion v u w α hk f, all_masks_eq_powerset]
  apply Finset.sum_congr rfl
  intro m _
  let e := (maskWords (S := A) m).trans (Equiv.prodComm _ _)
  have hm (x : I → A) :
      (∏ i ∈ m, v (x i)) = maskWeight m (fun _ => v) (maskWords m x).1 :=
    (Finset.prod_coe_sort m fun i => v (x i)).symm
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type (fun ba : ({i : I // i ∉ m} → A) × (↥m → A) =>
    (mixtureMaskMass α m : ℂ) * ((outsideWeight m (fun _ => u) ba.1 : ℂ) *
      ((maskWeight m (fun _ => v) ba.2 : ℂ) * f ((maskWords m).symm (ba.2,ba.1)))))]
  apply Fintype.sum_equiv e
  intro x
  simp only [Finset.prod_mul_distrib, Finset.prod_const, ← Complex.ofReal_prod, hm, mixture_outsideWeight_eq,
    mixtureMaskMass, Complex.ofReal_mul, Complex.ofReal_pow, e, Equiv.trans_apply,
    Equiv.prodComm_apply, Prod.swap, Prod.mk.eta, Equiv.symm_apply_apply]
  ring


/-- The data needed to specify one fixed surviving word experiment. -/
abbrev MixtureIndex (I A : Type*) [DecidableEq I] :=
  Σ m : Finset I, {i : I // i ∉ m} → A

@[expose] noncomputable def mixtureIndexMass {I A : Type*} [Fintype I] [DecidableEq I]
    (α : ℝ) (u : A → ℝ) (b : MixtureIndex I A) : ℝ :=
  mixtureMaskMass α b.1 * outsideWeight b.1 (fun _ => u) b.2

theorem mixtureIndexMass_nonneg {I A : Type*} [Fintype I] [DecidableEq I]
    (α : ℝ) (u : A → ℝ) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hu : ∀ a, 0 ≤ u a)
    (b : MixtureIndex I A) : 0 ≤ mixtureIndexMass α u b :=
  mul_nonneg (mixtureMaskMass_nonneg α hα₀ hα₁ b.1)
    (Finset.prod_nonneg fun _ _ => hu _)

theorem mixtureIndexMass_total {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    (α : ℝ) (u : A → ℝ) (hu : ∑ a, u a = 1) :
    (∑ b : MixtureIndex I A, mixtureIndexMass α u b) = 1 := by
  have hword (m : Finset I) :
      (∑ b : {i : I // i ∉ m} → A, outsideWeight m (fun _ => u) b) = 1 := by
    unfold outsideWeight
    rw [← Fintype.prod_sum]
    simp [hu]
  rw [Fintype.sum_sigma]
  simp only [mixtureIndexMass, ← Finset.mul_sum, hword, mul_one, mixtureMaskMass_total]

theorem product_mixture_restrict_sigma {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    (v u w : A → ℝ) (α : ℝ) (hk : ∀ a, w a = α * v a + (1-α) * u a)
    (f : (I → A) → ℂ) :
    (∑ x : I → A, (∏ i, (w (x i) : ℂ)) * f x) =
      ∑ b : MixtureIndex I A, (mixtureIndexMass α u b : ℂ) *
        ∑ a : ↥b.1 → A, (maskWeight b.1 (fun _ => v) a : ℂ) *
          f ((maskWords b.1).symm (a,b.2)) := by
  rw [product_mixture_restrict_exact v u w α hk f, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [mixtureIndexMass, Complex.ofReal_mul, mul_assoc]


/-- Symmetric ternary correlation is bounded by two pure swap averages
after an exact Bernoulli mixture restriction. -/
theorem ternary_mixture_correlation_fourth_le {I : Type*} [Fintype I] [DecidableEq I]
    (u w : SymmetricPathAtom → ℝ) (α : ℝ)
    (hk : ∀ a, w a = α * symmetricAtomMass a + (1-α) * u a)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hu : ∀ a, 0 ≤ u a) (hu₁ : ∑ a, u a = 1)
    (f : (I → SymmetricPathAtom) → ℂ)
    (f₁ f₃ : (b : MixtureIndex I SymmetricPathAtom) → (↥b.1 → Sym3) → ℂ)
    (g : (b : MixtureIndex I SymmetricPathAtom) → (↥b.1 → SymmetricPathAtom) → ℂ)
    (hg : ∀ b S x, g b (swapSymmetricWord S x) = g b x) (hg₁ : ∀ b x, ‖g b x‖ ≤ 1)
    (hf : ∀ b a, f ((maskWords b.1).symm (a,b.2)) =
      (f₁ b (outerWordPair a).1 * f₃ b (outerWordPair a).2) * g b a) :
    ‖∑ x : I → SymmetricPathAtom, (∏ i, (w (x i) : ℂ)) * f x‖ ^ 4 ≤
      (∑ b, mixtureIndexMass α u b * wordSwapEnergy symUniform (f₁ b) (f₁ b)) *
      (∑ b, mixtureIndexMass α u b * wordSwapEnergy symUniform (f₃ b) (f₃ b)) := by
  rw [product_mixture_restrict_sigma _ _ _ α hk f]
  let Q := mixtureIndexMass (I := I) α u
  let B (b : MixtureIndex I SymmetricPathAtom) := wordSwapEnergy symUniform (f₁ b) (f₁ b)
  let C (b : MixtureIndex I SymmetricPathAtom) := wordSwapEnergy symUniform (f₃ b) (f₃ b)
  let z (b : MixtureIndex I SymmetricPathAtom) :=
    ∑ a : ↥b.1 → SymmetricPathAtom, (maskWeight b.1 (fun _ => symmetricAtomMass) a : ℂ) *
      f ((maskWords b.1).symm (a,b.2))
  have hQ : ∀ b, 0 ≤ Q b := mixtureIndexMass_nonneg α u hα₀ hα₁ hu
  have hz (b) : ‖z b‖ ^ 4 ≤ B b * C b := by
    dsimp [z, B, C]
    simp_rw [hf, maskWeight, Complex.ofReal_prod]
    exact symmetric_restricted_fourth_le (f₁ b) (f₃ b) (g b) (hg b) (hg₁ b)
  have hn : ‖∑ b, (Q b : ℂ) * z b‖ ≤ ∑ b, Q b * ‖z b‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun b _ => by
      simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hQ b)]
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 4).trans
    (sum_fourth_le_sum_mul_sum_of_pointwise Finset.univ Q (fun b => ‖z b‖) B C
      (fun b _ => hQ b) (mixtureIndexMass_total α u hu₁) (fun b _ => norm_nonneg _)
      (fun b _ => wordSwapEnergy_nonneg _ _ _ symUniform_nonneg)
      (fun b _ => wordSwapEnergy_nonneg _ _ _ symUniform_nonneg) (fun b _ => hz b))

end Green17
