module
public import Green17.PathNormalization

/-! Marginal and support computations for a finite three-edge path law. -/
public section
open scoped BigOperators
namespace Green17

@[expose] noncomputable def leftMass {L X Y : Type*} [Fintype L] [Fintype Y]
    (w : L → X → Y → ℝ) (x : X) : ℝ :=
  ∑ l, ∑ y, w l x y

@[expose] noncomputable def rightMass {L X Y : Type*} [Fintype L] [Fintype X]
    (w : L → X → Y → ℝ) (y : Y) : ℝ :=
  ∑ l, ∑ x, w l x y

@[expose] noncomputable def canonicalPathMass {L X Y : Type*}
    [Fintype L] [Fintype X] [Fintype Y] (w : L → X → Y → ℝ) :=
  path3Mass w (leftMass w) (rightMass w)

theorem canonicalPathMass_nonneg {L X Y : Type*}
    [Fintype L] [Fintype X] [Fintype Y]
    (w : L → X → Y → ℝ) (hw : ∀ l x y, 0 ≤ w l x y) (l : Triple L) (x : X) (y : Y) :
    0 ≤ canonicalPathMass w l x y := by
  unfold canonicalPathMass path3Mass
  exact Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun u _ =>
    div_nonneg (mul_nonneg (mul_nonneg (hw _ _ _) (hw _ _ _)) (hw _ _ _))
      (mul_nonneg
        (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hw a b v)
        (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hw a u b))

theorem canonicalPathMass_pos_iff {L X Y : Type*}
    [Fintype L] [Fintype X] [Fintype Y]
    (w : L → X → Y → ℝ) (hw : ∀ l x y, 0 ≤ w l x y) (l : Triple L) (x : X) (y : Y) :
    0 < canonicalPathMass w l x y ↔ path3 (fun a u v => 0 < w a u v) l x y := by
  classical
  let G (v : Y) (u : X) :=
    w l.1 x v * w l.2.1 u v * w l.2.2 u y / (rightMass w v * leftMass w u)
  have h0 (v u) : 0 ≤ G v u := by
    apply div_nonneg (mul_nonneg (mul_nonneg (hw _ _ _) (hw _ _ _)) (hw _ _ _))
    exact mul_nonneg
      (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hw a b v)
      (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hw a u b)
  change (0 < ∑ v, ∑ u, G v u) ↔ _
  rw [Finset.sum_pos_iff_of_nonneg (fun v _ => Finset.sum_nonneg fun u _ => h0 v u)]
  simp only [Finset.sum_pos_iff_of_nonneg (fun u _ => h0 _ u), Finset.mem_univ, true_and]
  unfold path3
  refine exists_congr fun v => exists_congr fun u => ?_
  constructor
  · intro h
    have h1 : w l.1 x v ≠ 0 := by
      intro hh; simp [G, hh] at h
    have h2 : w l.2.1 u v ≠ 0 := by
      intro hh; simp [G, hh] at h
    have h3 : w l.2.2 u y ≠ 0 := by
      intro hh; simp [G, hh] at h
    exact ⟨lt_of_le_of_ne (hw _ _ _) h1.symm, lt_of_le_of_ne (hw _ _ _) h2.symm,
      lt_of_le_of_ne (hw _ _ _) h3.symm⟩
  · rintro ⟨h1,h2,h3⟩
    have hL := h2.trans_le (edge_le_left_marginal w (leftMass w) hw (fun _ => rfl) l.2.1 u v)
    have hR := h2.trans_le (edge_le_left_marginal (fun a v u => w a u v) (rightMass w)
      (fun a v u => hw a u v) (fun _ => rfl) l.2.1 v u)
    exact div_pos (mul_pos (mul_pos h1 h2) h3) (mul_pos hR hL)

theorem canonicalPathMass_total {L X Y : Type*}
    [Fintype L] [Fintype X] [Fintype Y]
    (w : L → X → Y → ℝ) (hw : ∀ l x y, 0 ≤ w l x y) :
    (∑ a : Triple L, ∑ x : X, ∑ y : Y, canonicalPathMass w a x y) = ∑ l, ∑ x, ∑ y, w l x y :=
  path3Mass_total_eq w _ _ hw (fun _ => rfl) (fun _ => rfl)


theorem leftMass_canonicalPathMass {L X Y : Type*}
    [Fintype L] [Fintype X] [Fintype Y] (w : L → X → Y → ℝ)
    (hw : ∀ l x y, 0 ≤ w l x y) (x : X) :
    leftMass (canonicalPathMass w) x = leftMass w x := by
  unfold leftMass
  simp only [Fintype.sum_prod_type, Triple]
  apply Finset.sum_congr rfl
  intro a _
  exact path3Mass_first_pair_marginal w _ _ hw (fun _ => rfl) (fun _ => rfl) a x

theorem rightMass_canonicalPathMass {L X Y : Type*}
    [Fintype L] [Fintype X] [Fintype Y] (w : L → X → Y → ℝ)
    (hw : ∀ l x y, 0 ≤ w l x y) (y : Y) :
    rightMass (canonicalPathMass w) y = rightMass w y := by
  calc
    _ = ∑ a : L, ∑ b : L, ∑ c : L, ∑ x : X, canonicalPathMass w (a,b,c) x y := by
      simp only [rightMass, Fintype.sum_prod_type, Triple]
    _ = ∑ a : L, ∑ c : L, ∑ b : L, ∑ x : X, canonicalPathMass w (a,b,c) x y :=
      Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c : L, ∑ a : L, ∑ b : L, ∑ x : X, canonicalPathMass w (a,b,c) x y :=
      Finset.sum_comm
    _ = ∑ c : L, ∑ b : L, ∑ a : L, ∑ x : X, canonicalPathMass w (a,b,c) x y :=
      Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun c _ =>
      path3Mass_last_pair_marginal w _ _ hw (fun _ => rfl) (fun _ => rfl) c y

end Green17
