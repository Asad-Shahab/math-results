module
public import Green17.SchmidtSwapBoost
public import Green17.ProductOverlapProbe

/-! Exact column extraction survives arbitrary further restrictions,
and therefore transfers squared overlap by freezing the probe block. -/
public section
open scoped BigOperators
namespace Green17

theorem columnProbe_rect_inner {A D : Type*} [Fintype A] [Fintype D]
    (u : A → ℝ) (v : D → ℝ) (F : A → D → ℂ) (G : A → ℂ) (P : D → ℂ) :
    finiteWeightedInner (fun z : A × D => u z.1 * v z.2)
      (fun z => F z.1 z.2) (fun z => G z.1 * P z.2) =
      finiteWeightedInner v (fun y => finiteWeightedInner u (fun x => F x y) G) P := by
  rw [finiteWeightedInner_rect_right]
  unfold finiteWeightedInner
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem boostedFactor_freeze_slice {A J S : Type*} [Fintype A] [Fintype J]
    [DecidableEq J] [Fintype S] (u : A → ℝ) (v : J → S → ℝ)
    (F : A → (J → S) → ℂ) (H : (J → S) → ℂ) (G : A → ℂ) (d : ℂ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ i a, 0 ≤ v i a) (h1 : ∀ i, ∑ a, v i a = 1)
    (hG : ∑ x, u x*‖G x‖^2 = 1)
    (hcol : ∀ y, finiteWeightedInner u (fun x => F x y) G = d*H y)
    (p : J → Prop) [DecidablePred p] (z : {i : J // ¬p i} → S) :
    wordProductOverlapSq (fun i : {i : J // p i} => v i.val) (maskSlice p H z) * ‖d‖^2 ≤
      ∑ x, u x * wordProductOverlapSq (fun i : {i : J // p i} => v i.val) (maskSlice p (F x) z) := by
  apply wordProductOverlapSq_probe_freeze u (fun i : {i : J // p i} => v i.val)
    (fun x => maskSlice p (F x) z) (maskSlice p H z) G d hu (fun i => hv i.val)
    (fun i => h1 i.val) hG
  intro P
  rw [columnProbe_rect_inner u (fun y : {i : J // p i} → S => ∏ j, v j.val (y j))
    (fun x => maskSlice p (F x) z) G P]
  have h (y : {i : J // p i} → S) :
      finiteWeightedInner u (fun x => maskSlice p (F x) z y) G = d*maskSlice p H z y :=
    hcol (fun i => if hp : p i then y ⟨i,hp⟩ else z ⟨i,hp⟩)
  simp_rw [h]
  exact finiteWeightedInner_scale_left _ _ _ _

end Green17
#print axioms Green17.boostedFactor_freeze_slice
