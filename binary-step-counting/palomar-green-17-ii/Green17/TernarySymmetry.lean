module
public import Green17.TernaryPath
public import Green17.PathLaw

/-! A common choice of endpoints for the third path, invariant under exchange of
the outer labels. This is the support-selection step in BKLM VI §3.3.2. -/
public section
open scoped BigOperators
namespace Green17

theorem common_path_completion_exists (m other : Sym3) :
    ∃ yz : Triple Sym3 × Triple Sym3,
      path3 (fun l y z => secondPath l y z) (m,m,other) yz.1 yz.2 ∧
      path3 (fun l y z => secondPath l y z) (other,m,m) yz.1 yz.2 := by
  obtain ⟨y,z,h,h'⟩ := third_path_symmetric_support m other
  exact ⟨(y,z),h,h'⟩

/-- Pick the same completion for the pair in both orientations, by indexing
it by the middle symbol and by the symbol not chosen as middle. -/
noncomputable def commonPathCompletion (a m b : Sym3) : Triple Sym3 × Triple Sym3 :=
  Classical.choose (common_path_completion_exists m (if a = m then b else a))

theorem commonPathCompletion_swap (a m b : Sym3) (hm : m = a ∨ m = b) :
    commonPathCompletion a m b = commonPathCompletion b m a := by
  rcases hm with rfl | rfl
  · by_cases h : b = m
    · subst b; rfl
    · simp [commonPathCompletion, h]
  · by_cases h : a = m
    · subst a; rfl
    · simp [commonPathCompletion, h]

theorem commonPathCompletion_spec (a m b : Sym3) (hm : m = a ∨ m = b) :
    path3 (fun l y z => secondPath l y z) (a,m,b)
      (commonPathCompletion a m b).1 (commonPathCompletion a m b).2 := by
  by_cases h : a = m
  · subst m
    simpa [commonPathCompletion] using
      (Classical.choose_spec (common_path_completion_exists a b)).1
  · have hb : m = b := hm.resolve_left (Ne.symm h)
    subst m
    simpa [commonPathCompletion, h] using
      (Classical.choose_spec (common_path_completion_exists b a)).2

/-- Draw the outer labels independently uniformly and choose the middle
label uniformly from the two endpoints, keeping multiplicity if they agree. -/
noncomputable def symmetricPathAverage
    (f : Sym3 → Sym3 → Sym3 → (Triple Sym3 × Triple Sym3) → ℂ) : ℂ :=
  (∑ a : Sym3, ∑ b : Sym3,
    (f a a b (commonPathCompletion a a b) + f a b b (commonPathCompletion a b b))) / 18

/-- This prescribed symmetric sublaw is invariant under exchanging its outer
symbols without changing the remaining two coordinates. -/
theorem symmetricPathAverage_swap
    (f : Sym3 → Sym3 → Sym3 → (Triple Sym3 × Triple Sym3) → ℂ) :
    symmetricPathAverage (fun a m b yz => f b m a yz) = symmetricPathAverage f := by
  classical
  unfold symmetricPathAverage
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  dsimp only
  rw [commonPathCompletion_swap b b a (Or.inl rfl),
    commonPathCompletion_swap b a a (Or.inr rfl), add_comm]

/-- In a finite experiment a nonnegative sublaw supported on positive atoms
is dominated by a fixed positive multiple of the original experiment. -/
theorem finite_sublaw_positive_domination {A : Type*} (s : Finset A)
    (w v : A → ℝ) (h0w : ∀ a ∈ s, 0 ≤ w a)
    (h0v : ∀ a ∈ s, 0 ≤ v a) (hs : ∀ a ∈ s, 0 < v a → 0 < w a) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1/2 ∧ ∀ a ∈ s, α * v a ≤ w a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1/2, by norm_num, le_rfl, by simp⟩
  | @insert j s hj ih =>
    have mem (a : A) (ha : a ∈ s) : a ∈ insert j s := Finset.mem_insert_of_mem ha
    obtain ⟨α,hα,hα1,hαw⟩ := ih (fun a ha => h0w a (mem a ha))
      (fun a ha => h0v a (mem a ha)) (fun a ha => hs a (mem a ha))
    have hj' : j ∈ insert j s := Finset.mem_insert_self _ _
    by_cases hp : 0 < v j
    · let β := min α (w j / v j)
      refine ⟨β, lt_min hα (div_pos (hs j hj' hp) hp),
        (min_le_left _ _).trans hα1, ?_⟩
      intro a ha
      rcases Finset.mem_insert.mp ha with h | h
      · subst a
        exact (le_div_iff₀ hp).mp (min_le_right _ _)
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (h0v _ (mem a h))).trans (hαw _ h)
    · refine ⟨α,hα,hα1,?_⟩
      intro a ha
      rcases Finset.mem_insert.mp ha with h | h
      · subst a
        have hz : v j = 0 := le_antisymm (le_of_not_gt hp) (h0v j hj')
        rw [hz, mul_zero]
        exact h0w j hj'
      · exact hαw _ h

/-- Subtracting the dominated sublaw and renormalizing gives a probability law. -/
theorem finite_sublaw_mixture {A : Type*} (s : Finset A)
    (w v : A → ℝ) (h0w : ∀ a ∈ s, 0 ≤ w a)
    (h0v : ∀ a ∈ s, 0 ≤ v a) (hs : ∀ a ∈ s, 0 < v a → 0 < w a)
    (hw : ∑ a ∈ s, w a = 1) (hv : ∑ a ∈ s, v a = 1) :
    ∃ (α : ℝ) (u : A → ℝ), 0 < α ∧ α < 1 ∧ (∀ a ∈ s, 0 ≤ u a) ∧
      (∑ a ∈ s, u a) = 1 ∧ ∀ a ∈ s, w a = α * v a + (1-α) * u a := by
  obtain ⟨α,hα,hαhalf,hd⟩ := finite_sublaw_positive_domination s w v h0w h0v hs
  have hα1 : α < 1 := hαhalf.trans_lt (by norm_num)
  have hpos := sub_pos.mpr hα1
  let u : A → ℝ := fun a => (w a - α * v a) / (1-α)
  refine ⟨α,u,hα,hα1,(fun a ha => div_nonneg (sub_nonneg.mpr (hd a ha)) hpos.le),?_,?_⟩
  · dsimp [u]
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hw, hv, mul_one]
    exact mul_inv_cancel₀ hpos.ne'
  · intro a _
    dsimp [u]
    rw [mul_div_cancel₀ _ hpos.ne']
    ring

/-- Literal mass of the BKLM symmetric local law. -/
noncomputable def symmetricPathMass (a m b : Sym3)
    (yz : Triple Sym3 × Triple Sym3) : ℝ :=
  if yz = commonPathCompletion a m b then
    ((if m = a then (1 : ℝ) else 0) + (if m = b then 1 else 0)) / 18 else 0

theorem symmetricPathMass_nonneg (a m b : Sym3) (yz : Triple Sym3 × Triple Sym3) :
    0 ≤ symmetricPathMass a m b yz := by
  unfold symmetricPathMass
  split
  · apply div_nonneg _ (by norm_num)
    apply add_nonneg <;> split <;> norm_num
  · exact le_rfl

theorem symmetricPathMass_support (a m b : Sym3) (yz : Triple Sym3 × Triple Sym3)
    (h : 0 < symmetricPathMass a m b yz) :
    path3 (fun l y z => secondPath l y z) (a,m,b) yz.1 yz.2 := by
  by_cases hy : yz = commonPathCompletion a m b
  · have hm : m = a ∨ m = b := by
      by_contra! hn
      simp [symmetricPathMass, hy, hn.1, hn.2] at h
    subst yz
    exact commonPathCompletion_spec a m b hm
  · exfalso
    simp [symmetricPathMass, hy] at h

theorem symmetricPathMass_swap (a m b : Sym3) (yz : Triple Sym3 × Triple Sym3) :
    symmetricPathMass a m b yz = symmetricPathMass b m a yz := by
  by_cases hm : m = a ∨ m = b
  · simp only [symmetricPathMass, commonPathCompletion_swap a m b hm]
    rw [add_comm (if m = a then (1 : ℝ) else 0)]
  · push Not at hm
    simp [symmetricPathMass, hm.1, hm.2]

theorem symmetricPathMass_sum_yz (a m b : Sym3) :
    (∑ yz : Triple Sym3 × Triple Sym3, symmetricPathMass a m b yz) =
      ((if m = a then (1 : ℝ) else 0) + (if m = b then 1 else 0)) / 18 := by
  classical
  rw [Finset.sum_eq_single (commonPathCompletion a m b)]
  · simp [symmetricPathMass]
  · intro yz _ h
    simp [symmetricPathMass, h]
  · simp

theorem symmetricPathMass_sum_middle (a b : Sym3) :
    (∑ m : Sym3, ∑ yz : Triple Sym3 × Triple Sym3, symmetricPathMass a m b yz) = (1 : ℝ) / 9 := by
  classical
  have hunit (t : Sym3) : (∑ m : Sym3, if m = t then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_eq_single t]
    · simp
    · intro y _ hy
      simp [hy]
    · simp
  simp_rw [symmetricPathMass_sum_yz, div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_add_distrib, hunit, hunit]
  norm_num

/-- Pack the three new labels and the two retained endpoint symbols. -/
abbrev SymmetricPathAtom :=
  Sym3 × Sym3 × Sym3 × (Triple Sym3 × Triple Sym3)

@[expose] noncomputable def symmetricAtomMass (s : SymmetricPathAtom) : ℝ :=
  symmetricPathMass s.1 s.2.1 s.2.2.1 s.2.2.2

theorem symmetricAtomMass_total :
    (∑ s : SymmetricPathAtom, symmetricAtomMass s) = 1 := by
  classical
  calc
    _ = ∑ a : Sym3, ∑ m : Sym3, ∑ b : Sym3, ∑ yz : Triple Sym3 × Triple Sym3,
          symmetricPathMass a m b yz := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro m _
      rw [Fintype.sum_prod_type]
      rfl
    _ = ∑ a : Sym3, ∑ b : Sym3, (1 : ℝ) / 9 := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      exact symmetricPathMass_sum_middle a b
    _ = _ := by norm_num [Finset.sum_const, Fintype.card_fin]

theorem actual_path_admits_symmetric_mixture
    (w : SymmetricPathAtom → ℝ) (hw0 : ∀ s, 0 ≤ w s) (hw1 : ∑ s, w s = 1)
    (hpos : ∀ a m b (yz : Triple Sym3 × Triple Sym3),
      path3 (fun l y z => secondPath l y z) (a,m,b) yz.1 yz.2 →
        0 < w (a,m,b,yz)) :
    ∃ (α : ℝ) (u : SymmetricPathAtom → ℝ), 0 < α ∧ α < 1 ∧ (∀ s, 0 ≤ u s) ∧
      (∑ s, u s) = 1 ∧ ∀ s, w s = α * symmetricAtomMass s + (1-α) * u s := by
  have hwpos (s : SymmetricPathAtom) (hs : 0 < symmetricAtomMass s) : 0 < w s := by
    rcases s with ⟨a,m,b,yz⟩
    exact hpos a m b yz (symmetricPathMass_support a m b yz hs)
  obtain ⟨α,u,hα,hα',hu,hu',hr⟩ :=
    finite_sublaw_mixture Finset.univ w symmetricAtomMass
      (fun s _ => hw0 s) (fun s _ => symmetricPathMass_nonneg _ _ _ _)
      (fun s _ => hwpos s) hw1 symmetricAtomMass_total
  exact ⟨α,u,hα,hα',fun s => hu s (Finset.mem_univ s),hu',fun s => hr s (Finset.mem_univ s)⟩

/-- The third-path law gives positive mass to every certified symmetric atom
once the second-path weights have their certified support. -/
theorem third_path_law_mixture
    (w : Sym3 → Triple Sym3 → Triple Sym3 → ℝ)
    (p q : Triple Sym3 → ℝ)
    (hw0 : ∀ l x y, 0 ≤ w l x y)
    (hp : ∀ x, 0 < p x) (hq : ∀ y, 0 < q y)
    (hs : ∀ l x y, secondPath l x y → 0 < w l x y)
    (hw1 : ∑ s : SymmetricPathAtom,
      path3Mass w p q (s.1,s.2.1,s.2.2.1) s.2.2.2.1 s.2.2.2.2 = 1) :
    ∃ (α : ℝ) (u : SymmetricPathAtom → ℝ), 0 < α ∧ α < 1 ∧ (∀ s, 0 ≤ u s) ∧
      (∑ s, u s) = 1 ∧ ∀ s,
        path3Mass w p q (s.1,s.2.1,s.2.2.1) s.2.2.2.1 s.2.2.2.2 =
          α * symmetricAtomMass s + (1-α) * u s := by
  let W := fun (s : SymmetricPathAtom) =>
    path3Mass w p q (s.1,s.2.1,s.2.2.1) s.2.2.2.1 s.2.2.2.2
  have hW (s : SymmetricPathAtom) : 0 ≤ W s := by
    unfold W path3Mass
    exact Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun x _ =>
      div_nonneg (mul_nonneg (mul_nonneg (hw0 _ _ _) (hw0 _ _ _)) (hw0 _ _ _))
        (mul_nonneg (hq y).le (hp x).le)
  refine actual_path_admits_symmetric_mixture W hW hw1 ?_
  intro a m b yz h
  obtain ⟨y',x',h1,h2,h3⟩ := h
  exact path3Mass_pos_of_support w p q hw0 hp hq (a,m,b) yz.1 yz.2
    ⟨y',x',hs _ _ _ h1,hs _ _ _ h2,hs _ _ _ h3⟩

end Green17
