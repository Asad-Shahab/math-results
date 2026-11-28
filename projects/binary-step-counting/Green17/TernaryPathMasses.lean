module
public import Green17.PathMarginals
public import Green17.RestrictedRoles

/-! The actual three consecutive path experiments for the ternary law. -/
public section
open scoped BigOperators
namespace Green17

/-- Uniform weight on the six ordered ternary progression atoms. -/
@[expose] noncomputable def ternaryBaseMass (y x z : Sym3) : ℝ :=
  if ternaryAtomSupport x y z then 1/6 else 0

theorem ternaryBaseMass_nonneg (y x z : Sym3) :
    0 ≤ ternaryBaseMass y x z := by
  unfold ternaryBaseMass
  split <;> norm_num

theorem ternaryBaseMass_pos (y x z : Sym3) :
    0 < ternaryBaseMass y x z ↔ ternaryAtomSupport x y z := by
  unfold ternaryBaseMass
  split <;> simp_all

theorem ternaryBaseMass_total : (∑ y : Sym3, ∑ x : Sym3, ∑ z : Sym3, ternaryBaseMass y x z) = 1 := by
  norm_num [Fin.sum_univ_succ, ternaryBaseMass, ternaryAtomSupport]

/-- Make the middle label a triple, retaining the single outer roles. -/
@[expose] noncomputable def ternaryPathMassOne (z x : Sym3) (y : Triple Sym3) : ℝ :=
  canonicalPathMass ternaryBaseMass y x z

/-- Make the final label a triple. -/
@[expose] noncomputable def ternaryPathMassTwo (x : Sym3) (y z : Triple Sym3) : ℝ :=
  canonicalPathMass ternaryPathMassOne z x y

/-- Make the first label a triple and expose the symmetric atom packing. -/
@[expose] noncomputable def ternaryPathMassThree (s : SymmetricPathAtom) : ℝ :=
  canonicalPathMass ternaryPathMassTwo (s.1,s.2.1,s.2.2.1) s.2.2.2.1 s.2.2.2.2

theorem ternaryPathMassOne_nonneg (z x : Sym3) (y : Triple Sym3) :
    0 ≤ ternaryPathMassOne z x y :=
  canonicalPathMass_nonneg _ ternaryBaseMass_nonneg _ _ _

theorem ternaryPathMassTwo_nonneg (x : Sym3) (y z : Triple Sym3) :
    0 ≤ ternaryPathMassTwo x y z :=
  canonicalPathMass_nonneg _ ternaryPathMassOne_nonneg _ _ _

theorem ternaryPathMassThree_nonneg (s : SymmetricPathAtom) :
    0 ≤ ternaryPathMassThree s :=
  canonicalPathMass_nonneg _ ternaryPathMassTwo_nonneg _ _ _

theorem ternaryPathMassOne_pos (z x : Sym3) (y : Triple Sym3) :
    0 < ternaryPathMassOne z x y ↔ firstPath x y z := by
  unfold ternaryPathMassOne firstPath
  rw [canonicalPathMass_pos_iff _ ternaryBaseMass_nonneg]
  simp only [path3, ternaryBaseMass_pos]

theorem ternaryPathMassTwo_pos (x : Sym3) (y z : Triple Sym3) :
    0 < ternaryPathMassTwo x y z ↔ secondPath x y z := by
  unfold ternaryPathMassTwo secondPath
  rw [canonicalPathMass_pos_iff _ ternaryPathMassOne_nonneg]
  simp only [path3, ternaryPathMassOne_pos]

theorem ternaryPathMassThree_pos (a m b : Sym3) (yz : Triple Sym3 × Triple Sym3) :
    0 < ternaryPathMassThree (a,m,b,yz) ↔
      path3 secondPath (a,m,b) yz.1 yz.2 := by
  unfold ternaryPathMassThree
  rw [canonicalPathMass_pos_iff _ ternaryPathMassTwo_nonneg]
  simp only [path3, ternaryPathMassTwo_pos]

theorem ternaryPathMassOne_total :
    (∑ z : Sym3, ∑ x : Sym3, ∑ y : Triple Sym3, ternaryPathMassOne z x y) = 1 := by
  unfold ternaryPathMassOne
  rw [Finset.sum_comm]
  simp_rw [show ∀ x : Sym3, (∑ z : Sym3, ∑ y : Triple Sym3, canonicalPathMass ternaryBaseMass y x z) =
      ∑ y : Triple Sym3, ∑ z : Sym3, canonicalPathMass ternaryBaseMass y x z from fun _ => Finset.sum_comm]
  rw [Finset.sum_comm, canonicalPathMass_total _ ternaryBaseMass_nonneg, ternaryBaseMass_total]

theorem ternaryPathMassTwo_total :
    (∑ x : Sym3, ∑ y : Triple Sym3, ∑ z : Triple Sym3, ternaryPathMassTwo x y z) = 1 := by
  unfold ternaryPathMassTwo
  simp_rw [show ∀ x : Sym3, (∑ y : Triple Sym3, ∑ z : Triple Sym3, canonicalPathMass ternaryPathMassOne z x y) =
      ∑ z : Triple Sym3, ∑ y : Triple Sym3, canonicalPathMass ternaryPathMassOne z x y from fun _ => Finset.sum_comm]
  rw [Finset.sum_comm, canonicalPathMass_total _ ternaryPathMassOne_nonneg, ternaryPathMassOne_total]

theorem ternaryPathMassThree_total : (∑ s : SymmetricPathAtom, ternaryPathMassThree s) = 1 := by
  have hh := canonicalPathMass_total ternaryPathMassTwo ternaryPathMassTwo_nonneg
  rw [ternaryPathMassTwo_total] at hh
  simp only [Fintype.sum_prod_type, Triple] at hh
  simpa only [ternaryPathMassThree, SymmetricPathAtom, Fintype.sum_prod_type, Triple] using hh

/-- Positive mixture coefficient for the fully concrete third-path law. -/
theorem concrete_third_path_mixture :
    ∃ (α : ℝ) (u : SymmetricPathAtom → ℝ), 0 < α ∧ α < 1 ∧ (∀ s, 0 ≤ u s) ∧
      (∑ s, u s) = 1 ∧ ∀ s,
        ternaryPathMassThree s = α * symmetricAtomMass s + (1-α) * u s :=
  actual_path_admits_symmetric_mixture ternaryPathMassThree ternaryPathMassThree_nonneg
    ternaryPathMassThree_total (fun a m b yz => (ternaryPathMassThree_pos a m b yz).mpr)


theorem ternaryBaseMass_left_uniform (a : Sym3) : leftMass ternaryBaseMass a = 1/3 := by
  fin_cases a <;> norm_num [leftMass, Fin.sum_univ_succ, ternaryBaseMass, ternaryAtomSupport]

theorem ternaryPathMassOne_left_uniform (a : Sym3) : leftMass ternaryPathMassOne a = 1/3 := by
  calc
    _ = leftMass (canonicalPathMass ternaryBaseMass) a := by
      unfold leftMass ternaryPathMassOne
      exact Finset.sum_comm
    _ = _ := (leftMass_canonicalPathMass _ ternaryBaseMass_nonneg a).trans
      (ternaryBaseMass_left_uniform a)

theorem ternaryPathMassTwo_left_uniform (a : Sym3) :
    (∑ z : Triple Sym3, ∑ y : Triple Sym3, ternaryPathMassTwo a y z) = 1/3 :=
  (leftMass_canonicalPathMass _ ternaryPathMassOne_nonneg a).trans
    (ternaryPathMassOne_left_uniform a)

/-- The first of the three outer labels of the third-path law is uniform. -/
theorem ternaryPathMassThree_first_uniform (a : Sym3) :
    (∑ m : Sym3, ∑ b : Sym3, ∑ yz : Triple Sym3 × Triple Sym3, ternaryPathMassThree (a,m,b,yz)) = 1/3 := by
  let K := canonicalPathMass ternaryPathMassTwo
  calc
    _ = ∑ m : Sym3, ∑ b : Sym3, ∑ y : Triple Sym3, ∑ z : Triple Sym3, K (a,m,b) y z := by
      simp only [ternaryPathMassThree, Fintype.sum_prod_type, K]
    _ = ∑ m : Sym3, ∑ y : Triple Sym3, ∑ b : Sym3, ∑ z : Triple Sym3, K (a,m,b) y z :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ y : Triple Sym3, ∑ m : Sym3, ∑ b : Sym3, ∑ z : Triple Sym3, K (a,m,b) y z :=
      Finset.sum_comm
    _ = ∑ y : Triple Sym3, ∑ z : Triple Sym3, ternaryPathMassTwo a y z :=
      Finset.sum_congr rfl fun y _ =>
        path3Mass_first_pair_marginal _ _ _ ternaryPathMassTwo_nonneg (fun _ => rfl) (fun _ => rfl) a y
    _ = _ := Finset.sum_comm.trans (ternaryPathMassTwo_left_uniform a)

/-- The last of the three outer labels also retains the original uniform law. -/
theorem ternaryPathMassThree_last_uniform (b : Sym3) :
    (∑ m : Sym3, ∑ a : Sym3, ∑ yz : Triple Sym3 × Triple Sym3, ternaryPathMassThree (a,m,b,yz)) = 1/3 := by
  let K := canonicalPathMass ternaryPathMassTwo
  calc
    _ = ∑ m : Sym3, ∑ a : Sym3, ∑ y : Triple Sym3, ∑ z : Triple Sym3, K (a,m,b) y z := by
      simp only [ternaryPathMassThree, Fintype.sum_prod_type, K]
    _ = ∑ m : Sym3, ∑ a : Sym3, ∑ z : Triple Sym3, ∑ y : Triple Sym3, K (a,m,b) y z :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ m : Sym3, ∑ z : Triple Sym3, ∑ a : Sym3, ∑ y : Triple Sym3, K (a,m,b) y z :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ z : Triple Sym3, ∑ m : Sym3, ∑ a : Sym3, ∑ y : Triple Sym3, K (a,m,b) y z :=
      Finset.sum_comm
    _ = ∑ z : Triple Sym3, ∑ y : Triple Sym3, ternaryPathMassTwo b y z :=
      Finset.sum_congr rfl fun z _ =>
        path3Mass_last_pair_marginal _ _ _ ternaryPathMassTwo_nonneg (fun _ => rfl) (fun _ => rfl) b z
    _ = _ := ternaryPathMassTwo_left_uniform b


theorem symmetricAtomMass_first_uniform (a : Sym3) :
    (∑ m : Sym3, ∑ b : Sym3, ∑ yz : Triple Sym3 × Triple Sym3, symmetricAtomMass (a,m,b,yz)) = 1/3 := by
  rw [Finset.sum_comm]
  simp_rw [show ∀ b : Sym3,
    (∑ m : Sym3, ∑ yz : Triple Sym3 × Triple Sym3, symmetricAtomMass (a,m,b,yz)) = (1:ℝ)/9
    from fun b => symmetricPathMass_sum_middle a b]
  norm_num [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]

theorem symmetricAtomMass_last_uniform (b : Sym3) :
    (∑ m : Sym3, ∑ a : Sym3, ∑ yz : Triple Sym3 × Triple Sym3, symmetricAtomMass (a,m,b,yz)) = 1/3 := by
  rw [Finset.sum_comm]
  simp_rw [show ∀ a : Sym3,
    (∑ m : Sym3, ∑ yz : Triple Sym3 × Triple Sym3, symmetricAtomMass (a,m,b,yz)) = (1:ℝ)/9
    from fun a => symmetricPathMass_sum_middle a b]
  norm_num [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]

theorem residual_first_uniform (α : ℝ) (u : SymmetricPathAtom → ℝ) (hα : α < 1)
    (hk : ∀ s, ternaryPathMassThree s = α * symmetricAtomMass s + (1-α) * u s)
    (a : Sym3) :
    (∑ m : Sym3, ∑ b : Sym3, ∑ yz : Triple Sym3 × Triple Sym3, u (a,m,b,yz)) = 1/3 := by
  have h := ternaryPathMassThree_first_uniform a
  simp_rw [hk, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  rw [symmetricAtomMass_first_uniform] at h
  have eq0 : (1-α) *
      ((∑ m : Sym3, ∑ b : Sym3, ∑ yz : Triple Sym3 × Triple Sym3, u (a,m,b,yz))-1/3) = 0 := by
    linarith [show (1-α) *
      ((∑ m : Sym3, ∑ b : Sym3, ∑ yz : Triple Sym3 × Triple Sym3, u (a,m,b,yz))-1/3) =
      α*(1/3) + (1-α)*(∑ m : Sym3, ∑ b : Sym3, ∑ yz : Triple Sym3 × Triple Sym3, u (a,m,b,yz)) - 1/3
      by ring]
  exact sub_eq_zero.mp (eq_zero_of_ne_zero_of_mul_left_eq_zero (sub_ne_zero.mpr hα.ne') eq0)

theorem residual_last_uniform (α : ℝ) (u : SymmetricPathAtom → ℝ) (hα : α < 1)
    (hk : ∀ s, ternaryPathMassThree s = α * symmetricAtomMass s + (1-α) * u s)
    (b : Sym3) :
    (∑ m : Sym3, ∑ a : Sym3, ∑ yz : Triple Sym3 × Triple Sym3, u (a,m,b,yz)) = 1/3 := by
  have h := ternaryPathMassThree_last_uniform b
  simp_rw [hk, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  rw [symmetricAtomMass_last_uniform] at h
  have eq0 : (1-α) *
      ((∑ m : Sym3, ∑ a : Sym3, ∑ yz : Triple Sym3 × Triple Sym3, u (a,m,b,yz))-1/3) = 0 := by
    linarith [show (1-α) *
      ((∑ m : Sym3, ∑ a : Sym3, ∑ yz : Triple Sym3 × Triple Sym3, u (a,m,b,yz))-1/3) =
      α*(1/3) + (1-α)*(∑ m : Sym3, ∑ a : Sym3, ∑ yz : Triple Sym3 × Triple Sym3, u (a,m,b,yz)) - 1/3
      by ring]
  exact sub_eq_zero.mp (eq_zero_of_ne_zero_of_mul_left_eq_zero (sub_ne_zero.mpr hα.ne') eq0)

end Green17
