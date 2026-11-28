module

public import Green17.CoordinateDeletion
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Equiv.Set

/-! Direct finite tensor-product bound after deletion of coordinates. -/

public section

open scoped BigOperators

namespace Green17

/-- The exact remaining-coordinate factorization for a finite product of
one-coordinate laws. Each alphabet S may be the entire local triple atom
alphabet, so the bound respects the joint three-role law. -/
theorem norm_tensor_phase_test_off_deleted_le {I S : Type*} [Fintype I] [DecidableEq I]
    [Fintype S]
    (u : Finset I) (w : I → S → ℝ) (z : I → S → ℂ)
    (fn : ({i : I // i ∉ u} → S) → ℂ)
    (h0 : ∀ i j, 0 ≤ w i j) (h1 : ∀ i, ∑ j, w i j = 1)
    (hz : ∀ i j, ‖z i j‖ ≤ 1) (hfn : ∀ y, ‖fn y‖ ≤ 1) :
    ‖∑ x : I → S, (∏ i, (w i (x i) : ℂ) * z i (x i)) * fn (fun i => x i)‖ ≤
      Real.exp (-(∑ i ∈ u, (1 - ‖∑ a : S, (w i a : ℂ) * z i a‖))) := by
  classical
  let X := {i : I // i ∈ u} → S
  let Y := {i : I // i ∉ u} → S
  let wx (x : X) := ∏ i : {i : I // i ∈ u}, w i (x i)
  let wy (y : Y) := ∏ i : {i : I // i ∉ u}, w i (y i)
  let zx (x : X) := ∏ i : {i : I // i ∈ u}, z i (x i)
  let zy (y : Y) := ∏ i : {i : I // i ∉ u}, z i (y i)
  let e : (I → S) ≃ X × Y := Equiv.piEquivPiSubtypeProd (· ∈ u) (fun _ => S)
  have hsplit :
      (∑ x : I → S, (∏ i, (w i (x i) : ℂ) * z i (x i)) * fn (fun i => x i)) =
        ∑ p : X × Y, ((wx p.1 : ℂ) * zx p.1) * ((wy p.2 : ℂ) * zy p.2 * fn p.2) := by
    apply Fintype.sum_equiv e
    intro x
    change (∏ i, (w i (x i) : ℂ) * z i (x i)) * fn (fun i => x i) =
      ((wx (fun i => x i) : ℂ) * zx (fun i => x i)) *
        ((wy (fun i => x i) : ℂ) * zy (fun i => x i) * fn (fun i => x i))
    dsimp [wx, wy, zx, zy]
    push_cast
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← mul_assoc]
    congr 1
    let f (i : I) := (w i (x i) : ℂ) * z i (x i)
    have hcompl : (∏ i : {i : I // i ∉ u}, f i) = ∏ i ∈ uᶜ, f i :=
      (Finset.prod_subtype (uᶜ) (fun i => Finset.mem_compl) f).symm
    change (∏ i, f i) = (∏ i ∈ u.attach, f i) * ∏ i : {i : I // i ∉ u}, f i
    have hu : Disjoint u uᶜ := Finset.disjoint_left.mpr fun i hi hic => Finset.mem_compl.mp hic hi
    rw [Finset.prod_attach, hcompl, ← Finset.prod_union hu]
    simp
  have hweight0 (y : Y) : 0 ≤ wy y := Finset.prod_nonneg fun i _ => h0 i (y i)
  have hweight1 : ∑ y : Y, wy y = 1 := by
    dsimp [wy]
    rw [← Fintype.prod_sum]
    simp [h1]
  have hremain (y : Y) : ‖zy y‖ ≤ 1 := by
    dsimp [zy]
    rw [Complex.norm_prod]
    exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => hz i (y i))
  rw [hsplit, Fintype.sum_prod_type]
  refine (norm_independent_phase_test_le Finset.univ Finset.univ wx wy zx zy fn
    (fun j _ => hweight0 j) hweight1 (fun j _ => hremain j) (fun j _ => hfn j)).trans ?_
  have hmean : (∑ x : X, (wx x : ℂ) * zx x) =
      ∏ i : {i : I // i ∈ u}, ∑ j : S, (w i j : ℂ) * z i j := by
    dsimp [wx, zx]
    push_cast
    simp_rw [← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum (fun (i : {i : I // i ∈ u}) j => (w i j : ℂ) * z i j)).symm
  rw [hmean]
  have h := norm_prod_le_exp_neg_deficit
    (Finset.univ : Finset {i : I // i ∈ u})
    (fun i => ∑ j : S, (w i j : ℂ) * z i j)
  rw [Finset.sum_subtype u (p := fun i => i ∈ u) (fun _ => Iff.rfl)
    (fun (i : I) => 1 - ‖∑ j : S, (w i j : ℂ) * z i j‖)]
  exact h

end Green17
