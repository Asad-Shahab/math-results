module
public import Green17.AdaptiveActionLaw
public import Green17.BernoulliOverlapMonotone
public import Mathlib.Data.Fintype.Option

/-! Each round supplies a fresh coin and letter on every original
coordinate. A removed coordinate remembers its first exposed letter. -/
public section
open scoped BigOperators
namespace Green17
open Classical

abbrev HalfSymbol (S : Type*) := Bool × S

/-- None is a survivor; some a is frozen to a. -/
@[expose] def halfActionRow {S : Type*} : (t : ℕ) → (Fin t → HalfSymbol S) → Option S
  | 0, _ => none
  | t+1, a => if (a 0).1 then halfActionRow t (fun j => a j.succ) else some (a 0).2

@[expose] noncomputable def halfSymbolMass {S : Type*} (w : S → ℝ) (a : HalfSymbol S) : ℝ :=
  (1/2) * w a.2

@[expose] noncomputable def halfOutputMass {S : Type*} (w : S → ℝ) (k : ℝ) : Option S → ℝ
  | none => k
  | some a => (1-k) * w a

theorem halfSymbolMass_total {S : Type*} [Fintype S]
    (w : S → ℝ) (h1 : ∑ a, w a = 1) : ∑ a : HalfSymbol S, halfSymbolMass w a = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [halfSymbolMass, ← Finset.mul_sum, h1, mul_one]
  norm_num

theorem halfRowWeight_total {S : Type*} [Fintype S] (w : S → ℝ) (h1 : ∑ a, w a = 1)
    (t : ℕ) : ∑ a : Fin t → HalfSymbol S, ∏ j, halfSymbolMass w (a j) = 1 :=
  wordProductMass_total (fun (_ : Fin t) => halfSymbolMass w) (fun _ => halfSymbolMass_total w h1)

theorem halfActionRow_mass {S : Type*} [Fintype S] [DecidableEq S]
    (w : S → ℝ) (h1 : ∑ a, w a = 1) (t : ℕ) (o : Option S) :
    (∑ a : Fin t → HalfSymbol S,
      if halfActionRow t a = o then ∏ j, halfSymbolMass w (a j) else 0) =
    halfOutputMass w ((1/2)^t) o := by
  induction t with
  | zero => cases o <;> simp [halfActionRow,halfOutputMass]
  | succ t ih =>
    let G (a : HalfSymbol S × (Fin t → HalfSymbol S)) : ℝ :=
      if (if a.1.1 then halfActionRow t a.2 else some a.1.2) = o then
        halfSymbolMass w a.1 * ∏ j, halfSymbolMass w (a.2 j) else 0
    rw [Fintype.sum_equiv (actionWordConsEquiv _ t) _ G (fun a => by
      rw [Fin.prod_univ_succ]
      change _ = if (if (a 0).1 then halfActionRow t (fun j => a j.succ)
        else some (a 0).2) = o then _ else 0
      rw [halfActionRow]
      by_cases he : (if (a 0).1 then halfActionRow t (fun j => a j.succ) else some (a 0).2) = o <;> simp only [he, ite_true, ite_false] <;> rfl)]
    rw [Fintype.sum_prod_type]
    have hk (b : HalfSymbol S) :
        (∑ a : Fin t → HalfSymbol S, G (b,a)) =
        halfSymbolMass w b *
          (if b.1 then halfOutputMass w ((1/2)^t) o
           else if some b.2 = o then 1 else 0) := by
      cases h : b.1
      · by_cases he : some b.2 = o
        · simp only [G, h, Bool.false_eq_true, ite_false, he, ite_true, ← Finset.mul_sum,
            halfRowWeight_total w h1, mul_one]
        · simp [G,h,he]
      · simp only [G,h,ite_true]
        rw [← ih, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : halfActionRow t x = o <;> simp [hx]
    simp only [hk]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false, halfSymbolMass]
    have hrec :
        (∑ a, (1/2 : ℝ) * w a * halfOutputMass w ((1/2)^t) o) =
          (1/2) * halfOutputMass w ((1/2)^t) o := by
      simp [← Finset.sum_mul, ← Finset.mul_sum, h1]
    rw [hrec]
    cases o with
    | none => simp [halfOutputMass,pow_succ,mul_comm]
    | some a =>
      simp only [Option.some.injEq, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, halfOutputMass,pow_succ]
      ring

end Green17
#print axioms Green17.halfSymbolMass_total
#print axioms Green17.halfActionRow_mass
