module
public import Green17.PathLaw

/-! Normalization can be proved without assigning arbitrary conditionals
on zero-probability endpoint labels. -/
public section
open scoped BigOperators
namespace Green17

theorem edge_le_left_marginal {L X Y : Type*} [Fintype L] [Fintype Y]
    (w : L → X → Y → ℝ) (p : X → ℝ) (hw : ∀ l x y, 0 ≤ w l x y)
    (hm : ∀ x, ∑ l, ∑ y, w l x y = p x) (l : L) (x : X) (y : Y) :
    w l x y ≤ p x := by
  classical
  rw [← hm]
  have hy : w l x y ≤ ∑ y', w l x y' :=
    Finset.single_le_sum (fun a _ => hw l x a) (Finset.mem_univ y)
  exact hy.trans (Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => hw a x b)
    (Finset.mem_univ l))

/-- A zero conditional row contributes zero, while a nonzero row rescales
to one. Either way any numerator from an incident edge is preserved. -/
theorem incident_scale_sum {L X Y : Type*} [Fintype L] [Fintype Y]
    (w : L → X → Y → ℝ) (p : X → ℝ) (hw : ∀ l x y, 0 ≤ w l x y)
    (hm : ∀ x, ∑ l, ∑ y, w l x y = p x)
    (l : L) (x : X) (y : Y) (c : ℝ) :
    (w l x y / c) * (∑ k, ∑ z, w k x z / p x) = w l x y / c := by
  have hp : 0 ≤ p x := (hw l x y).trans (edge_le_left_marginal w p hw hm l x y)
  rcases hp.eq_or_lt with hz | hpos
  · have he : w l x y = 0 :=
      le_antisymm ((edge_le_left_marginal w p hw hm l x y).trans_eq hz.symm) (hw l x y)
    simp [he]
  · rw [sum_conditioned_edge_mass w p x hpos (hm x), mul_one]

/-- The three-edge walk preserves the first edge even when some unused
symbols have zero marginal mass. -/
theorem consecutive_path_retains_first_edge_zero_ok {L X Y : Type*}
    [Fintype L] [Fintype X] [Fintype Y]
    (w : L → X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ)
    (hw : ∀ l x y, 0 ≤ w l x y)
    (hpM : ∀ x, ∑ l, ∑ y, w l x y = p x)
    (hqM : ∀ y, ∑ l, ∑ x, w l x y = q y)
    (a : L) (x : X) (y : Y) :
    (∑ b : L, ∑ x' : X, ∑ c : L, ∑ y' : Y,
      w a x y * (w b x' y / q y) * (w c x' y' / p x')) = w a x y := by
  have ht (b : L) (x' : X) :
      (∑ c : L, ∑ y' : Y, (w b x' y / q y) * (w c x' y' / p x')) =
        w b x' y / q y := by
    simp only [← Finset.mul_sum]
    exact incident_scale_sum w p hw hpM b x' y (q y)
  simp only [mul_assoc, ← Finset.mul_sum] at *
  have H : w a x y * (∑ b : L, ∑ x' : X, w b x' y / q y) = w a x y := by
    simpa using incident_scale_sum (fun l y x => w l x y) q (fun l y x => hw l x y)
      hqM a y x 1
  simp_rw [ht]
  exact H


/-- Summing the path law over all new labels and the terminal endpoint
gives the original joint law of the initial endpoint and first label. -/
theorem path3Mass_first_pair_marginal {L X Y : Type*}
    [Fintype L] [Fintype X] [Fintype Y]
    (w : L → X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ)
    (hw : ∀ l x y, 0 ≤ w l x y)
    (hpM : ∀ x, ∑ l, ∑ y, w l x y = p x)
    (hqM : ∀ y, ∑ l, ∑ x, w l x y = q y) (a : L) (x : X) :
    (∑ b : L, ∑ c : L, ∑ z : Y, path3Mass w p q (a,b,c) x z) =
      ∑ y : Y, w a x y := by
  let F (b c : L) (z y : Y) (x' : X) :=
    w a x y * (w b x' y / q y) * (w c x' z / p x')
  calc
    _ = ∑ b, ∑ c, ∑ z, ∑ y, ∑ x', F b c z y x' := by
      unfold path3Mass
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
        Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun x' _ => ?_
      simp only [F, div_eq_mul_inv, mul_inv]
      ring
    _ = ∑ b, ∑ c, ∑ y, ∑ z, ∑ x', F b c z y x' :=
      Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ b, ∑ y, ∑ c, ∑ z, ∑ x', F b c z y x' :=
      Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ y, ∑ b, ∑ c, ∑ z, ∑ x', F b c z y x' := Finset.sum_comm
    _ = ∑ y, ∑ b, ∑ c, ∑ x', ∑ z, F b c z y x' :=
      Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ y, ∑ b, ∑ x', ∑ c, ∑ z, F b c z y x' :=
      Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun y _ =>
      consecutive_path_retains_first_edge_zero_ok w p q hw hpM hqM a x y


theorem path3Mass_total_eq {L X Y : Type*}
    [Fintype L] [Fintype X] [Fintype Y]
    (w : L → X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ)
    (hw : ∀ l x y, 0 ≤ w l x y)
    (hpM : ∀ x, ∑ l, ∑ y, w l x y = p x)
    (hqM : ∀ y, ∑ l, ∑ x, w l x y = q y) :
    (∑ l : Triple L, ∑ x : X, ∑ y : Y, path3Mass w p q l x y) =
      ∑ l : L, ∑ x : X, ∑ y : Y, w l x y := by
  calc
    _ = ∑ a : L, ∑ b : L, ∑ c : L, ∑ x : X, ∑ y : Y,
        path3Mass w p q (a,b,c) x y := by simp only [Fintype.sum_prod_type, Triple]
    _ = ∑ a : L, ∑ b : L, ∑ x : X, ∑ c : L, ∑ y : Y,
        path3Mass w p q (a,b,c) x y :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ a : L, ∑ x : X, ∑ b : L, ∑ c : L, ∑ y : Y,
        path3Mass w p q (a,b,c) x y :=
      Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ =>
      path3Mass_first_pair_marginal w p q hw hpM hqM a x


theorem path3Mass_reverse {L X Y : Type*} [Fintype X] [Fintype Y]
    (w : L → X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ)
    (a b c : L) (x : X) (z : Y) :
    path3Mass (fun l y x => w l x y) q p (c,b,a) z x =
      path3Mass w p q (a,b,c) x z := by
  unfold path3Mass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x' _
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem path3Mass_last_pair_marginal {L X Y : Type*}
    [Fintype L] [Fintype X] [Fintype Y]
    (w : L → X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ)
    (hw : ∀ l x y, 0 ≤ w l x y)
    (hpM : ∀ x, ∑ l, ∑ y, w l x y = p x)
    (hqM : ∀ y, ∑ l, ∑ x, w l x y = q y) (c : L) (z : Y) :
    (∑ b : L, ∑ a : L, ∑ x : X, path3Mass w p q (a,b,c) x z) =
      ∑ x : X, w c x z := by
  have h := path3Mass_first_pair_marginal (fun l y x => w l x y) q p
    (fun l y x => hw l x y) hqM hpM c z
  simp_rw [path3Mass_reverse] at h
  exact h

end Green17
