module
public import Green17.FixedPhaseThinning
public import Green17.GlobalPhaseChoice
public import Green17.ActiveActionMarginal

/-! Independently thinning a Bernoulli mask multiplies its retention density. -/
public section
open scoped BigOperators
namespace Green17
open Classical FixedPhaseThinning

theorem thinMask_eq_and {n : ℕ} (a b : Fin n → Bool) :
    thinMask (maskFinset a) (fun i => b i.val) = maskFinset (fun i => a i && b i) := by
  ext i
  simp only [thinMask,maskFinset,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,
    true_and,Bool.and_eq_true]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨(Finset.mem_filter.mp j.property).2,(Finset.mem_filter.mp hj).2⟩
  · rintro ⟨ha,hb⟩
    exact ⟨⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩,rfl⟩

private theorem bit_and_push (p q : ℝ) (x : Bool) :
    (∑ a : Bool × Bool, if (a.1 && a.2) = x
      then bernoulliBitMass p a.1 * bernoulliBitMass q a.2 else 0) =
      bernoulliBitMass (p*q) x := by
  cases x <;> simp [Fintype.sum_prod_type,bernoulliBitMass] <;> ring

theorem phase_thin_mask_expectation {n : ℕ} (p q : ℝ) (F : Finset (Fin n) → ℝ) :
    (∑ a : Fin n → Bool, bernoulliWordMass p a *
        ∑ b : maskFinset a → Bool, bernoulliWeight (fun _ => q) b *
          F (thinMask (maskFinset a) b)) =
      ∑ c : Fin n → Bool, bernoulliWordMass (p*q) c * F (maskFinset c) := by
  have hq : ∑ b : Bool, bernoulliBitMass q b = 1 := by simp [bernoulliBitMass]
  have h (a : Fin n → Bool) :
      (∑ b : maskFinset a → Bool, bernoulliWeight (fun _ => q) b * F (thinMask (maskFinset a) b)) =
        ∑ b : Fin n → Bool, bernoulliWordMass q b * F (maskFinset (fun i => a i && b i)) := by
    symm
    have H := productWord_sum_marginal (fun i => i ∈ maskFinset a)
      (fun _ => bernoulliBitMass q) (fun _ => hq) (fun b => F (thinMask (maskFinset a) b))
    calc
      _ = ∑ b : Fin n → Bool, (∏ i, bernoulliBitMass q (b i)) *
          F (thinMask (maskFinset a) (fun i => b i.val)) := by
        apply Finset.sum_congr rfl
        intro b _
        rw [thinMask_eq_and]
        rfl
      _ = _ := H.trans (by
        apply Finset.sum_congr
        · ext i
          simp
        · intro b _
          unfold bernoulliWeight
          congr 2
          ext i
          simp)
  simp_rw [h, Finset.mul_sum]
  let W (z : Bool × Bool) := bernoulliBitMass p z.1 * bernoulliBitMass q z.2
  let e := (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Bool) (fun _ => Bool)).symm
  calc
    _ = ∑ z : Fin n → Bool × Bool, (∏ i, W (z i)) *
        F (maskFinset (fun i => (z i).1 && (z i).2)) := by
      rw [← Fintype.sum_prod_type (fun z : (Fin n → Bool) × (Fin n → Bool) =>
        bernoulliWordMass p z.1 * (bernoulliWordMass q z.2 * F (maskFinset (fun i => z.1 i && z.2 i))))]
      apply Fintype.sum_equiv e
      intro z
      unfold bernoulliWordMass
      dsimp [e,W]
      rw [Finset.prod_mul_distrib]
      simp only [Equiv.arrowProdEquivProdArrow, Equiv.symm_mk, Equiv.coe_fn_mk]
      ring
    _ = _ := by
      rw [productWord_sum_pushforward (fun _ : Fin n => fun z : Bool × Bool => z.1 && z.2)
        (fun _ => W) (fun c => F (maskFinset c))]
      simp_rw [W,bit_and_push]
      rfl

#print axioms phase_thin_mask_expectation
end Green17
