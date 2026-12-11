module
public import Green17.CanonicalWickOperations
public import Green17.CanonicalWickRelabel
public import Green17.WickListOccurrences

public section
open MeasureTheory
open scoped BigOperators
namespace Green17.SymmetricChaos
open HermiteProduct

variable {J K ι : Type*} [Fintype ι] [DecidableEq ι]

theorem canonicalWickL2_degrees_congr [Fintype J] {D E : J → ℕ}
    (h : ∀ j, D j = E j) (A : ∀ j, (Fin (D j) → ι) → ℝ)
    (B : ∀ j, (Fin (E j) → ι) → ℝ) (hB : ∀ j, transportArray (h j) (A j) = B j) :
    canonicalWickL2 D A = canonicalWickL2 E B := by
  have heq : D=E := funext h
  subst E
  have hAB : A=B := funext (fun j => hB j)
  rw [hAB]

theorem canonicalWickL2_equiv_to [Fintype J] [Fintype K] (e : J ≃ K) (D : K → ℕ)
    (A : ∀ k, (Fin (D k) → ι) → ℝ) :
    canonicalWickL2 (fun j => D (e j)) (fun j => A (e j)) = canonicalWickL2 D A :=
  (canonicalWickL2_equiv e.symm D A).symm

@[expose] def wickConsPositionEquiv {a : J} (L : List J) :
    Unit ⊕ Fin L.length ≃ Fin (a::L).length where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (.inl ()) (fun j => .inr j)
  left_inv x := by rcases x with ⟨⟩ | i <;> simp
  right_inv x := by refine Fin.cases ?_ (fun j => ?_) x <;> simp

@[expose] noncomputable def canonicalListWickL2 (D : J → ℕ)
    (A : ∀ j, (Fin (D j) → ι) → ℝ) (L : List J) : (ι → ℝ) →₂[std ι] ℝ :=
  canonicalWickL2 (fun i : Fin L.length => D (L.get i)) (fun i => A (L.get i))

theorem canonicalListWick_cons (D : J → ℕ) (A : ∀ j, (Fin (D j) → ι) → ℝ)
    (a : J) (L : List J) :
    canonicalWickL2 (wickFreshDegrees (D a) (fun i : Fin L.length => D (L.get i)))
      (wickFreshArrays (A a) _ (fun i => A (L.get i))) =
      canonicalListWickL2 D A (a::L) := by
  let e := wickConsPositionEquiv (a := a) L
  unfold canonicalListWickL2
  rw [← canonicalWickL2_equiv_to e]
  apply canonicalWickL2_degrees_congr
  · rintro (⟨⟩|k) <;> rfl
  · rintro (⟨⟩|k) <;> rfl

theorem transportArray_label {D : J → ℕ} (A : ∀ j, (Fin (D j) → ι) → ℝ)
    {a b : J} (h : a=b) :
    transportArray (congrArg D h) (A a) = A b := by subst b; rfl

theorem canonicalListWick_erase (D : J → ℕ) (A : ∀ j, (Fin (D j) → ι) → ℝ)
    (L : List J) (j : Fin L.length) :
    canonicalWickL2 (fun k : {k : Fin L.length // k ≠ j} => D (L.get k.val))
      (fun k => A (L.get k.val)) =
      canonicalListWickL2 D A (L.eraseIdx j.val) := by
  let e := wkErasePositionEquiv L j
  unfold canonicalListWickL2
  rw [← canonicalWickL2_equiv_to e.symm]
  have hl (k : {k : Fin L.length // k ≠ j}) :
      L.get k.val = (L.eraseIdx j.val).get (e.symm k) := by
    have h := (wkErasePosition_get L j (e.symm k)).symm
    rw [show wkErasePositionEquiv L j (e.symm k) = k from e.apply_symm_apply k] at h
    exact h
  exact canonicalWickL2_degrees_congr (fun k => congrArg D (hl k)) _ _
    (fun k => transportArray_label A (hl k))

#print axioms canonicalListWick_cons
#print axioms canonicalListWick_erase
end Green17.SymmetricChaos
