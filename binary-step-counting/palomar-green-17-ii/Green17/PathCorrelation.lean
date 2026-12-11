module
public import Green17.SwapNorm
public import Green17.TernaryPath

/-! Two Cauchy–Schwarz steps in the BKLM three-edge path trick.
The matrix kernel absorbs the eliminated role's test and the joint density
relative to the product of the two endpoint marginals. -/
public section
open scoped BigOperators
namespace Green17

@[expose] noncomputable def forwardKernel {Y Z : Type*} [Fintype Z]
    (q : Z → ℝ) (K : Y → Z → ℂ) (h : Z → ℂ) (y : Y) : ℂ :=
  ∑ z, (q z : ℂ) * (K y z * h z)

@[expose] noncomputable def adjointKernel {Y Z : Type*} [Fintype Y]
    (p : Y → ℝ) (K : Y → Z → ℂ) (g : Y → ℂ) (z : Z) : ℂ :=
  ∑ y, (p y : ℂ) * (star (K y z) * g y)

/-- Exact finite weighted adjoint identity. -/
theorem kernel_weighted_adjoint {Y Z : Type*} [Fintype Y] [Fintype Z]
    (p : Y → ℝ) (q : Z → ℝ) (K : Y → Z → ℂ) (g : Y → ℂ) (h : Z → ℂ) :
    (∑ y, (p y : ℂ) * (forwardKernel q K h y * star (g y))) =
      ∑ z, (q z : ℂ) * (h z * star (adjointKernel p K g z)) := by
  classical
  unfold forwardKernel adjointKernel
  have hc (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
  simp only [star_sum, star_mul, star_star, hc]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- Marginal-normalized bounded tests allow the first squaring of correlation. -/
theorem kernel_path_first_square {Y Z : Type*} [Fintype Y] [Fintype Z]
    (p : Y → ℝ) (q : Z → ℝ) (K : Y → Z → ℂ) (g : Y → ℂ) (h : Z → ℂ)
    (hq0 : ∀ z, 0 ≤ q z) (hq1 : ∑ z, q z = 1) (hh : ∀ z, ‖h z‖ ≤ 1) :
    ‖∑ y, (p y : ℂ) * (forwardKernel q K h y * star (g y))‖ ^ 2 ≤
      ∑ z, q z * ‖adjointKernel p K g z‖ ^ 2 := by
  rw [kernel_weighted_adjoint]
  have hx := norm_square_weighted_gram_le Finset.univ q h (adjointKernel p K g)
    (fun z _ => hq0 z)
  have h₁ : (∑ z, q z * ‖h z‖^2) ≤ 1 := by
    calc
      _ ≤ ∑ z, q z := Finset.sum_le_sum fun z _ => by
        have hz := pow_le_pow_left₀ (norm_nonneg _) (hh z) 2
        simpa using mul_le_mul_of_nonneg_left hz (hq0 z)
      _ = 1 := hq1
  have h₂ : 0 ≤ ∑ z, q z * ‖adjointKernel p K g z‖ ^ 2 :=
    Finset.sum_nonneg (fun z _ => mul_nonneg (hq0 z) (sq_nonneg _))
  exact hx.trans ((mul_le_mul_of_nonneg_right h₁ h₂).trans_eq (one_mul _))

/-- The second squaring: the weighted square norm of the endpoint conditional
mean is controlled by the two-edge Gram kernel. -/
theorem kernel_path_second_square {Y Z : Type*} [Fintype Y] [Fintype Z]
    (p : Y → ℝ) (q : Z → ℝ) (K : Y → Z → ℂ) (g : Y → ℂ)
    (hp0 : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1) (hg : ∀ y, ‖g y‖ ≤ 1) :
    (∑ z, q z * ‖adjointKernel p K g z‖ ^ 2) ^ 2 ≤
      ∑ y, p y * ‖forwardKernel q K (adjointKernel p K g) y‖ ^ 2 := by
  have he : (∑ y, (p y : ℂ) *
      (forwardKernel q K (adjointKernel p K g) y * star (g y))) =
      ((∑ z, q z * ‖adjointKernel p K g z‖ ^ 2 : ℝ) : ℂ) := by
    rw [kernel_weighted_adjoint]
    push_cast
    apply Finset.sum_congr rfl
    intro z _
    congr 1
    simpa [Complex.normSq_eq_norm_sq] using Complex.mul_conj (adjointKernel p K g z)
  have hx := norm_square_weighted_gram_le Finset.univ p
    (forwardKernel q K (adjointKernel p K g)) g (fun y _ => hp0 y)
  rw [he, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hx
  have h₁ : (∑ y, p y * ‖g y‖^2) ≤ 1 := by
    calc
      _ ≤ ∑ y, p y := Finset.sum_le_sum fun y _ => by
        have hy := pow_le_pow_left₀ (norm_nonneg _) (hg y) 2
        simpa using mul_le_mul_of_nonneg_left hy (hp0 y)
      _ = 1 := hp1
  have h₂ : 0 ≤ ∑ y, p y * ‖forwardKernel q K (adjointKernel p K g) y‖ ^ 2 :=
    Finset.sum_nonneg (fun y _ => mul_nonneg (hp0 y) (sq_nonneg _))
  exact hx.trans ((mul_le_mul_of_nonneg_left h₁ h₂).trans_eq (mul_one _))

/-- The three-edge conditional path conclusion for arbitrary finite endpoint
laws. It is exact for all marginal-normalized complex kernels. -/
theorem kernel_three_edge_path {Y Z : Type*} [Fintype Y] [Fintype Z]
    (p : Y → ℝ) (q : Z → ℝ) (K : Y → Z → ℂ) (g : Y → ℂ) (h : Z → ℂ)
    (hp0 : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1)
    (hq0 : ∀ z, 0 ≤ q z) (hq1 : ∑ z, q z = 1)
    (hg : ∀ y, ‖g y‖ ≤ 1) (hh : ∀ z, ‖h z‖ ≤ 1) :
    ‖∑ y, (p y : ℂ) * (forwardKernel q K h y * star (g y))‖ ^ 4 ≤
      ∑ y, p y * ‖forwardKernel q K (adjointKernel p K g) y‖ ^ 2 := by
  have h1 := kernel_path_first_square p q K g h hq0 hq1 hh
  have h2 := kernel_path_second_square p q K g hp0 hp1 hg
  have h3 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  rw [← pow_mul] at h3
  exact h3.trans h2

/-- A unit-bounded test remains unit bounded after conditioning through the
adjoint kernel whenever its absolute column masses are at most one. -/
theorem adjointKernel_norm_le_one {Y Z : Type*} [Fintype Y]
    (p : Y → ℝ) (K : Y → Z → ℂ) (g : Y → ℂ)
    (hp : ∀ y, 0 ≤ p y) (hg : ∀ y, ‖g y‖ ≤ 1)
    (hc : ∀ z, ∑ y, p y * ‖K y z‖ ≤ 1)
    (z : Z) : ‖adjointKernel p K g z‖ ≤ 1 := by
  unfold adjointKernel
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun y _ => ?_).trans (hc z))
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp y),
    norm_star, ← mul_assoc]
  exact mul_le_of_le_one_right (mul_nonneg (hp y) (norm_nonneg _)) (hg y)

/-- Exact four-edge identity giving a three-edge path with a modified terminal
test: moving the last conditional edge to the test recovers the positive square
of the forward-adjoint kernel. -/
theorem kernel_path_terminal_identity {Y Z : Type*} [Fintype Y] [Fintype Z]
    (p : Y → ℝ) (q : Z → ℝ) (K : Y → Z → ℂ) (g : Y → ℂ) :
    (∑ y, (p y : ℂ) *
      (forwardKernel q K (adjointKernel p K
        (forwardKernel q K (adjointKernel p K g))) y * star (g y))) =
      ((∑ y, p y * ‖forwardKernel q K (adjointKernel p K g) y‖^2 : ℝ) : ℂ) := by
  let L := adjointKernel p K g
  let A := forwardKernel q K L
  rw [kernel_weighted_adjoint]
  change (∑ z, (q z : ℂ) * (adjointKernel p K A z * star (L z))) = _
  have hh := kernel_weighted_adjoint p q K A L
  change (∑ y, (p y : ℂ) * (A y * star (A y))) =
    ∑ z, (q z : ℂ) * (L z * star (adjointKernel p K A z)) at hh
  have he := congrArg star hh
  have hc (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
  simp only [star_sum, star_mul, star_star, hc] at he
  rw [show (∑ z, (q z : ℂ) * (adjointKernel p K A z * star (L z))) =
      ∑ z, (adjointKernel p K A z * star (L z)) * (q z : ℂ) by
    apply Finset.sum_congr rfl
    intro z _
    ring, ← he]
  push_cast
  apply Finset.sum_congr rfl
  intro y _
  rw [mul_comm (A y * star (A y))]
  congr 1
  simpa [Complex.normSq_eq_norm_sq] using Complex.mul_conj (A y)

/-- The endpoint replacement preserves boundedness and raises the original
correlation lower bound to its fourth power for the extended path. -/
theorem kernel_path_correlation_transfer {Y Z : Type*} [Fintype Y] [Fintype Z]
    (p : Y → ℝ) (q : Z → ℝ) (K : Y → Z → ℂ) (g : Y → ℂ) (h : Z → ℂ)
    (hp0 : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1)
    (hq0 : ∀ z, 0 ≤ q z) (hq1 : ∑ z, q z = 1)
    (hc : ∀ z, ∑ y, p y * ‖K y z‖ ≤ 1)
    (hg : ∀ y, ‖g y‖ ≤ 1) (hh : ∀ z, ‖h z‖ ≤ 1) :
    ∃ h' : Z → ℂ, (∀ z, ‖h' z‖ ≤ 1) ∧
      ‖∑ y, (p y : ℂ) * (forwardKernel q K h y * star (g y))‖ ^ 4 ≤
        ‖∑ y, (p y : ℂ) * (forwardKernel q K
          (adjointKernel p K (forwardKernel q K h')) y * star (g y))‖ := by
  refine ⟨adjointKernel p K g, adjointKernel_norm_le_one p K g hp0 hg hc, ?_⟩
  rw [kernel_path_terminal_identity, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg fun y _ => mul_nonneg (hp0 y) (sq_nonneg _))]
  exact kernel_three_edge_path p q K g h hp0 hp1 hq0 hq1 hg hh

/-- Three-step path mass, expressed using the original joint weights and
the two interior conditioning marginals. -/
@[expose] noncomputable def path3Mass {L X Y : Type*} [Fintype X] [Fintype Y]
    (w : L → X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ)
    (l : Triple L) (x : X) (y : Y) : ℝ :=
  ∑ y', ∑ x', w l.1 x y' * w l.2.1 x' y' * w l.2.2 x' y /
    (q y' * p x')

/-- The support certificate gives a strictly positive atom of the path law.
It is enough to work with the positive marginal alphabets. -/
theorem path3Mass_pos_of_support {L X Y : Type*} [Fintype X] [Fintype Y]
    (w : L → X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ)
    (hw : ∀ l x y, 0 ≤ w l x y)
    (hp : ∀ x, 0 < p x) (hq : ∀ y, 0 < q y)
    (l : Triple L) (x : X) (y : Y)
    (hs : path3 (fun l x y => 0 < w l x y) l x y) :
    0 < path3Mass w p q l x y := by
  classical
  obtain ⟨y',x',h1,h2,h3⟩ := hs
  unfold path3Mass
  have h0 (v : Y) (u : X) : 0 ≤
      w l.1 x v * w l.2.1 u v * w l.2.2 u y / (q v * p u) :=
    div_nonneg (mul_nonneg (mul_nonneg (hw _ _ _) (hw _ _ _)) (hw _ _ _))
      (mul_nonneg (hq _).le (hp _).le)
  have hh : 0 < w l.1 x y' * w l.2.1 x' y' * w l.2.2 x' y / (q y' * p x') :=
    div_pos (mul_pos (mul_pos h1 h2) h3) (mul_pos (hq _) (hp _))
  have hf : 0 < (∑ u : X, w l.1 x y' * w l.2.1 u y' * w l.2.2 u y / (q y' * p u)) :=
    hh.trans_le (Finset.single_le_sum (fun u _ => h0 y' u) (Finset.mem_univ x'))
  exact hf.trans_le (Finset.single_le_sum
    (fun v _ => Finset.sum_nonneg (fun u _ => h0 v u)) (Finset.mem_univ y'))

end Green17
