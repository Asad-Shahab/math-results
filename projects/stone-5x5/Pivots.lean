import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

namespace StoneFive.Pivots
open scoped Matrix symmDiff
abbrev I := Fin 5
abbrev V := I → ℝ
abbrev M := Matrix I I ℝ
abbrev Mask := Finset I

def minor (A : M) (S : Mask) : ℝ :=
  @Matrix.det _ _ (Subtype.fintype (fun i : I => i ∈ S)) _ _ (A.toSquareBlockProp (fun i => i ∈ S))

def mix (S : Mask) (x y : V) : V := fun i => if i ∈ S then y i else x i

def rows (S : Mask) (A B : M) : M := fun i j => if i ∈ S then B i j else A i j
def G (A : M) (S : Mask) := rows S 1 A
def H (A : M) (S : Mask) := rows S A 1

/-- The valid principal pivot exchanges the input and output coordinates in S. -/
def IsPivot (A : M) (S : Mask) (B : M) : Prop :=
  ∀ x y : V, y = A *ᵥ x ↔ mix S y x = B *ᵥ mix S x y

def NN (z : V) := ∀ i, 0 ≤ z i
def Compl (z w : V) := ∀ i, z i*w i=0
def Q0 (A : M) := ∀ q : V, (∃ z, NN z ∧ NN (A *ᵥ z + q)) →
  ∃ z, NN z ∧ NN (A *ᵥ z + q) ∧ Compl z (A *ᵥ z + q)
def E0 (A : M) := ∀ z : V, NN z → z ≠ 0 → ∃ i, 0 < z i ∧ 0 ≤ (A *ᵥ z) i
def E0f (A : M) := ∀ S B, IsPivot A S B → E0 B
def P0 (A : M) := ∀ S, 0 ≤ minor A S

theorem det_G (A : M) (S : Mask) : (G A S).det = minor A S := by
  let p := fun i : I => i ∈ S
  have hzero (i : I) (hi : ¬p i) (j : I) (hj : p j) : G A S i j = 0 := by
    have hne : i ≠ j := fun h => hi (h ▸ hj)
    simp [G,rows,p] at *
    simp [hi,hne]
  rw [Matrix.twoBlockTriangular_det _ p hzero]
  have ha : (G A S).toSquareBlockProp p = A.toSquareBlockProp p := by
    ext i j; change (if (i : I) ∈ S then _ else _) = A i j; simp
  have hb : (G A S).toSquareBlockProp (fun i => ¬p i) = 1 := by
    ext i j
    change (if (i : I) ∈ S then _ else _) = _
    have hi : (i : I) ∉ S := i.2
    simp only [ite_eq_right hi, Matrix.one_apply,Subtype.ext_iff]
  rw [ha,hb,Matrix.det_one,mul_one]
  rfl

private theorem mix_twice (S : Mask) (x y : V) : mix S (mix S x y) (mix S y x) = x := by
  funext i; by_cases h : i ∈ S <;> simp [mix,h]

private theorem mix_compose (S T : Mask) (x y : V) :
    mix T (mix S x y) (mix S y x) = mix (S ∆ T) x y := by
  funext i; by_cases h : i ∈ S <;> by_cases k : i ∈ T <;> simp [mix,Finset.mem_symmDiff,h,k]

private theorem rows_vec (S : Mask) (A B : M) (x : V) :
    rows S A B *ᵥ x = mix S (A *ᵥ x) (B *ᵥ x) := by
  funext i; by_cases h : i ∈ S <;> simp [Matrix.mulVec,dotProduct,rows,mix,h]

private theorem G_vec (A : M) (S : Mask) (x : V) : G A S *ᵥ x = mix S x (A *ᵥ x) := by
  simp [G,rows_vec]
private theorem H_vec (A : M) (S : Mask) (x : V) : H A S *ᵥ x = mix S (A *ᵥ x) x := by
  simp [H,rows_vec]

noncomputable def ppt (A : M) (S : Mask) : M := H A S * (G A S)⁻¹

theorem ppt_spec (A : M) (S : Mask) (valid : minor A S ≠ 0) : IsPivot A S (ppt A S) := by
  have hu : IsUnit (G A S).det := isUnit_iff_ne_zero.mpr ((det_G A S).trans_ne valid)
  intro x y
  constructor
  · rintro rfl
    rw [← G_vec,← H_vec,ppt,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul_cancel_right _ _ hu]
  · intro eqn
    let u := (G A S)⁻¹ *ᵥ mix S x y
    have hG : mix S u (A *ᵥ u) = mix S x y := by
      rw [← G_vec]; dsimp [u]; rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hu,Matrix.one_mulVec]
    have hH : mix S (A *ᵥ u) u = mix S y x := by
      rw [← H_vec,eqn,ppt,← Matrix.mulVec_mulVec]
    have hxu := congrArg₂ (mix S) hG hH
    have hyu := congrArg₂ (mix S) hH hG
    rw [mix_twice,mix_twice] at hxu hyu
    rw [← hxu,hyu]

theorem empty_pivot (A : M) : IsPivot A ∅ A := by
  intro x y
  have e (a b : V) : mix ∅ a b = a := by funext i; simp [mix]
  rw [e,e]

theorem pivot_symm {A B : M} {S : Mask} (p : IsPivot A S B) : IsPivot B S A := by
  intro x y
  have h := (p (mix S x y) (mix S y x)).symm
  simpa only [mix_twice] using h

theorem pivot_comp {A B D : M} {S T : Mask} (p : IsPivot A S B) (q : IsPivot B T D) :
    IsPivot A (S ∆ T) D := by
  intro x y
  simpa only [mix_compose] using ((p x y).trans (q (mix S x y) (mix S y x)))

theorem E0f_pivot {A B : M} {S : Mask} (p : IsPivot A S B) (h : E0f A) : E0f B :=
  fun _ _ q => h _ _ (pivot_comp p q)

theorem pivot_minor {A B : M} {S : Mask} (p : IsPivot A S B) (T : Mask) :
    minor B T * minor A S = minor A (S ∆ T) := by
  have e : G B T * G A S = G A (S ∆ T) := by
    apply Matrix.mulVec_injective
    funext x
    rw [← Matrix.mulVec_mulVec,G_vec,G_vec,G_vec,← (p x (A *ᵥ x)).mp rfl,mix_compose]
  rw [← det_G,← det_G,← det_G,← Matrix.det_mul,e]

private theorem mix_nn (S : Mask) {x y : V} (hx : NN x) (hy : NN y) : NN (mix S x y) := by
  intro i; by_cases h : i ∈ S <;> simp [mix,h,hx i,hy i]

private theorem mix_compl (S : Mask) {x y : V} (hc : Compl x y) :
    Compl (mix S x y) (mix S y x) := by
  intro i; by_cases h : i ∈ S <;> simp [mix,h,mul_comm,hc i]

private theorem mix_sub (S : Mask) (x y z w : V) :
    mix S (x-z) (y-w) = mix S x y - mix S z w := by
  funext i; by_cases h : i ∈ S <;> simp [mix,h]

/-- Complementarity solvability in each translate of the graph, expressed by pair differences. -/
theorem q0_iff_pairs (A : M) : Q0 A ↔
    ∀ z w : V, NN z → NN w → ∃ x y : V, NN x ∧ NN y ∧ Compl x y ∧ y-w=A *ᵥ (x-z) := by
  constructor
  · intro h z w hz hw
    have fw : A *ᵥ z + (w - A *ᵥ z) = w := by abel
    obtain ⟨x,hx,hy,hcomp⟩ := h (w - A *ᵥ z) ⟨z,hz,by rw [fw]; exact hw⟩
    exact ⟨x,_,hx,hy,hcomp,by rw [Matrix.mulVec_sub]; abel⟩
  · intro h q f
    obtain ⟨z,hz,hw⟩ := f
    obtain ⟨x,y,hx,hy,hc,he⟩ := h z (A *ᵥ z + q) hz hw
    rw [Matrix.mulVec_sub] at he
    have eqn : y = A *ᵥ x + q := by
      ext i; have e := congrFun he i
      simp only [Pi.sub_apply,Pi.add_apply] at e ⊢; linarith
    exact ⟨x,hx,eqn ▸ hy,eqn ▸ hc⟩

theorem Q0_pivot {A B : M} {S : Mask} (p : IsPivot A S B) (h : Q0 A) : Q0 B := by
  rw [q0_iff_pairs] at h ⊢
  intro z w hz hw
  obtain ⟨x,y,hx,hy,hc,he⟩ := h (mix S z w) (mix S w z) (mix_nn S hz hw) (mix_nn S hw hz)
  refine ⟨mix S x y,mix S y x,mix_nn S hx hy,mix_nn S hy hx,mix_compl S hc,?_⟩
  have e := (p _ _).mp he
  simpa only [mix_sub,mix_twice] using e

#print axioms ppt_spec
#print axioms pivot_minor
#print axioms Q0_pivot
#print axioms E0f_pivot

@[simp] theorem minor_empty (A : M) : minor A ∅ = 1 := by
  have he : G A ∅ = 1 := by ext i j; simp [G,rows]
  rw [← det_G,he,Matrix.det_one]

theorem pivot_valid {A B : M} {S : Mask} (p : IsPivot A S B) : minor A S ≠ 0 := by
  have e := pivot_minor p S
  intro hz
  simp [hz] at e

theorem pivot_unique {A B : M} {S : Mask} (p : IsPivot A S B) : B = ppt A S := by
  have hu : IsUnit (G A S).det := isUnit_iff_ne_zero.mpr ((det_G A S).trans_ne (pivot_valid p))
  have h : B * G A S = H A S := by
    apply Matrix.mulVec_injective; funext x
    rw [← Matrix.mulVec_mulVec,G_vec,H_vec,← (p x (A *ᵥ x)).mp rfl]
  rw [ppt,← h,Matrix.mul_nonsing_inv_cancel_right _ _ hu]

/-- This identifies the graph definition with quantification over exactly the nonsingular
principal pivots, with the matrix computed by an actual inverse. -/
theorem fully_iff (A : M) : E0f A ↔ ∀ S, minor A S ≠ 0 → E0 (ppt A S) := by
  constructor
  · intro h S hv; exact h S _ (ppt_spec _ _ hv)
  · intro h S B hp; rw [pivot_unique hp]; exact h S (pivot_valid hp)

def NegativeOrder (A : M) (k : ℕ) : Prop :=
  ∃ (R : Mask) (B : M) (C : Mask), IsPivot A R B ∧ C.card=k ∧ minor B C < 0

/-- A negative minor of least order throughout the valid pivot orbit, with every smaller
minor in every frame nonnegative. -/
theorem least_negative_frame {A : M} (hn : ¬ P0 A) :
    ∃ (R : Mask) (B : M) (C : Mask), IsPivot A R B ∧ minor B C < 0 ∧
      ∀ (T : Mask) (D : M), IsPivot A T D → ∀ U : Mask, U.card<C.card → 0 ≤ minor D U := by
  classical
  have ex : ∃ k, NegativeOrder A k := by
    by_contra! h
    apply hn
    intro S; by_contra! neg
    exact h S.card ⟨∅,A,S,empty_pivot A,rfl,neg⟩
  obtain ⟨R,B,C,p,hcard,hc⟩ := Nat.find_spec ex
  refine ⟨R,B,C,p,hc,?_⟩
  intro T D pivot U hlt
  by_contra! neg
  exact Nat.find_min ex (hcard ▸ hlt) ⟨T,D,U,pivot,rfl,neg⟩

/-- In the least-order negative frame, a minor is forced to zero whenever it and
its symmetric difference with the negative core both have smaller cardinality. -/
theorem zero_of_two_small {A B : M} {R C : Mask} (p : IsPivot A R B) (hc : minor B C < 0)
    (hmin : ∀ (T : Mask) (D : M), IsPivot A T D → ∀ U : Mask, U.card<C.card → 0 ≤ minor D U)
    (S : Mask) (hs : S.card<C.card) (ht : (C ∆ S).card<C.card) : minor B S=0 := by
  have q := ppt_spec B C hc.ne
  have eqn := pivot_minor q (C ∆ S)
  have hx : C ∆ (C ∆ S) = S := by
    ext i; simp
  rw [hx] at eqn
  have nonneg := hmin _ _ (pivot_comp p q) _ ht
  exact le_antisymm (eqn ▸ mul_nonpos_of_nonneg_of_nonpos nonneg hc.le) (hmin _ _ p _ hs)

theorem proper_core_minors_zero {A B : M} {R C : Mask} (p : IsPivot A R B) (hc : minor B C < 0)
    (hmin : ∀ (T : Mask) (D : M), IsPivot A T D → ∀ U : Mask, U.card<C.card → 0 ≤ minor D U)
    (S : Mask) (hne : S.Nonempty) (hs : S ⊂ C) : minor B S = 0 := by
  apply zero_of_two_small p hc hmin S (Finset.card_lt_card hs)
  have hx : C ∆ S = C \ S := by
    ext i; simp only [Finset.mem_symmDiff,Finset.mem_sdiff]
    constructor
    · rintro (h|h)
      · exact h
      · exact (h.2 (hs.le h.1)).elim
    · exact Or.inl
  rw [hx,Finset.card_sdiff_of_subset hs.le]
  have hpos := hne.card_pos
  have hlt := Finset.card_lt_card hs
  omega

#print axioms fully_iff
#print axioms least_negative_frame
#print axioms zero_of_two_small
#print axioms proper_core_minors_zero

end StoneFive.Pivots
