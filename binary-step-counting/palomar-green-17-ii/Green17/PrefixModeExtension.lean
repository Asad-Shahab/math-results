module
public import Green17.PhysicalSliceExpansion
public import Green17.PhysicalHeadScoreIsometry
public import Green17.InfiniteRawProductSplit

public section
open MeasureTheory
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17.PrefixHitting

variable {m n : ℕ}

@[expose] def extendPrefixMode (h : m ≤ n) (w : Fin m → Fin 3) (a : Fin n) : Fin 3 :=
  physicalSplice (fun _ => n) (i := 0) w (fun _ => 0) a

theorem extendPrefixMode_head (h : m ≤ n) (w : Fin m → Fin 3) (a : Fin m) :
    extendPrefixMode h w (Fin.castLE h a) = w a := by
  change (if hs : (Fin.castLE h a).val < m then w ⟨_,hs⟩ else 0) = _
  have ha : (Fin.castLE h a).val < m := a.isLt
  rw [dite_eq_left ha]
  rfl

theorem extendPrefixMode_injective (h : m ≤ n) : Function.Injective (extendPrefixMode h) := by
  intro a b h'
  funext j
  simpa only [extendPrefixMode_head] using congrFun h' (Fin.castLE h j)

@[expose] noncomputable def extendPrefixCoefficient {R : Type*} (h : m ≤ n)
    (c : (Fin m → Fin 3) → R → ℝ) (v : Fin n → Fin 3) : R → ℝ :=
  (Function.partialInv (extendPrefixMode h) v).elim 0 c

theorem extendPrefixCoefficient_at {R : Type*} (h : m ≤ n)
    (c : (Fin m → Fin 3) → R → ℝ) (w : Fin m → Fin 3) :
    extendPrefixCoefficient h c (extendPrefixMode h w) = c w := by
  unfold extendPrefixCoefficient
  rw [Function.partialInv_left (extendPrefixMode_injective h)]
  rfl

theorem extendPrefixCoefficient_zero {R : Type*} (h : m ≤ n)
    (c : (Fin m → Fin 3) → R → ℝ) (w : Fin n → Fin 3)
    (hw : w ∉ Set.range (extendPrefixMode h)) :
    extendPrefixCoefficient h c w = 0 := by
  have H : ¬ ∃ k, extendPrefixMode h k = w := hw
  simp [extendPrefixCoefficient,Function.partialInv,H]

theorem extendPrefixMode_score {B : Type*} (h : m ≤ n) (s : Fin 3 → B → ℝ)
    (hs : ∀ a, s 0 a = 1) (w : Fin m → Fin 3) (x : Fin n → B) :
    (∏ a, s (extendPrefixMode h w a) (x a)) = ∏ a, s (w a) (x (Fin.castLE h a)) := by
  have H := physicalSplice_prod (fun _ => n) (i := 0) h (fun a k => s k (x a)) w (fun _ => 0)
  simpa only [extendPrefixMode,hs,Finset.prod_const_one,mul_one] using H

/-- The same finite prefix polynomial padded with constant score modes
has exactly the same value in any larger prefix. -/
theorem extendPrefixPolynomial_eq {B R : Type*} (h : m ≤ n) (s : Fin 3 → B → ℝ)
    (hs : ∀ a, s 0 a = 1) (c : (Fin m → Fin 3) → R → ℝ) (z : R) (x : ℕ → B) :
    (∑ w : Fin n → Fin 3, (∏ a, s (w a) (x a.val)) * extendPrefixCoefficient h c w z) =
      ∑ w : Fin m → Fin 3, (∏ a, s (w a) (x a.val)) * c w z := by
  classical
  let e : (Fin m → Fin 3) ↪ (Fin n → Fin 3) := ⟨extendPrefixMode h,extendPrefixMode_injective h⟩
  let F (w : Fin n → Fin 3) := (∏ a, s (w a) (x a.val)) * extendPrefixCoefficient h c w z
  have he : (∑ w, F w) = ∑ w ∈ (Finset.univ : Finset (Fin m → Fin 3)).map e, F w := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro w _ hw
    have hn : w ∉ Set.range (extendPrefixMode h) := by
      rintro ⟨p,rfl⟩
      exact hw (Finset.mem_map.mpr ⟨p,Finset.mem_univ _,rfl⟩)
    simp [F,extendPrefixCoefficient_zero h c w hn]
  rw [show _ = ∑ w, F w from rfl,he,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro w _
  change (∏ a, s (extendPrefixMode h w a) (x a.val)) *
    extendPrefixCoefficient h c (extendPrefixMode h w) z = _
  rw [extendPrefixMode_score h s hs,extendPrefixCoefficient_at h c]
  rfl

#print axioms extendPrefixPolynomial_eq
end Green17.PhaseHaar
