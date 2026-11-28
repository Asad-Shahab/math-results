module
public import Green17.HalfActionWord

/-! On an ambient coordinate, retain an existing survivor only if its
initial fair color is the selected side and the new p-coin survives. -/
public section
open scoped BigOperators
namespace Green17
open Classical

abbrev ColoredTail (S : Type*) := Bool × (Bool × S)

@[expose] noncomputable def coloredTailMass {S : Type*} (w : S → ℝ) (p : ℝ)
    (a : ColoredTail S) : ℝ :=
  (1/2) * ((if a.2.1 then p else 1-p) * w a.2.2)

@[expose] def coloredTailApply {S : Type*} (side : Bool) (o : Option S)
    (a : ColoredTail S) : Option S :=
  match o with
  | some x => some x
  | none => if a.1 = side ∧ a.2.1 = true then none else some a.2.2

theorem coloredTailMass_total {S : Type*} [Fintype S] (w : S → ℝ) (p : ℝ)
    (h1 : ∑ a, w a = 1) : ∑ a : ColoredTail S, coloredTailMass w p a = 1 := by
  simp [coloredTailMass,Fintype.sum_prod_type, ← Finset.mul_sum,h1]

theorem coloredTailApply_none_mass {S : Type*} [Fintype S] [DecidableEq S]
    (w : S → ℝ) (p : ℝ) (h1 : ∑ a, w a = 1) (side : Bool) (o : Option S) :
    (∑ a : ColoredTail S, if coloredTailApply side none a = o then coloredTailMass w p a else 0) =
    halfOutputMass w (p/2) o := by
  cases side <;> cases o <;>
    simp [Fintype.sum_prod_type,coloredTailApply,coloredTailMass,
      ← Finset.mul_sum, h1, halfOutputMass] <;> ring

theorem coloredTailApply_mass {S : Type*} [Fintype S] [DecidableEq S]
    (w : S → ℝ) (q p : ℝ) (h1 : ∑ a, w a = 1) (side : Bool) (z : Option S) :
    (∑ a : Option S × ColoredTail S, if coloredTailApply side a.1 a.2 = z then
      halfOutputMass w q a.1 * coloredTailMass w p a.2 else 0) =
      halfOutputMass w (q*(p/2)) z := by
  rw [Fintype.sum_prod_type, Fintype.sum_option]
  have hnone : (∑ a : ColoredTail S, if coloredTailApply side none a = z then
      halfOutputMass w q none * coloredTailMass w p a else 0) =
      q * halfOutputMass w (p/2) z := by
    rw [← coloredTailApply_none_mass w p h1 side, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    split <;> simp [halfOutputMass, *]
  rw [hnone]
  have hsome (x : S) :
      (∑ a : ColoredTail S, if coloredTailApply side (some x) a = z then
        halfOutputMass w q (some x) * coloredTailMass w p a else 0) =
      if some x = z then (1-q)*w x else 0 := by
    by_cases h : some x = z
    · simp [coloredTailApply,h,halfOutputMass,← Finset.mul_sum,coloredTailMass_total w p h1]
    · simp [coloredTailApply,h]
  simp_rw [hsome]
  cases z with
  | none => simp [halfOutputMass]
  | some z =>
    simp only [halfOutputMass, Option.some.injEq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring

end Green17
#print axioms Green17.coloredTailApply_mass
