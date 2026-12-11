module
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.Linarith

/-! Grid endpoints may simultaneously avoid the atoms of countably many laws. -/
public section
namespace Green17.AtomFreeGrid
open Set MeasureTheory
open scoped ENNReal

theorem countable_atoms (μ : Measure ℝ) [SFinite μ] :
    Set.Countable {x : ℝ | 0 < μ {x}} :=
  Measure.countable_meas_pos_of_disjoint_iUnion
    (As := fun x : ℝ => {x}) (fun _ => measurableSet_singleton _)
    (fun _ _ h => Set.disjoint_singleton.mpr h)

theorem exists_offset_avoiding (q : ℝ) (hq : 0 < q) (A : Set ℝ) (hA : A.Countable) :
    ∃ o ∈ Ioo (0 : ℝ) q, ∀ k : ℤ, o + (k : ℝ)*q ∉ A := by
  let bad := (fun x : ℝ × ℤ => x.1-(x.2 : ℝ)*q) '' (A ×ˢ (univ : Set ℤ))
  have hb : bad.Countable := (hA.prod (Set.to_countable _)).image _
  have hn : ¬ Ioo (0 : ℝ) q ⊆ bad := by
    intro hsub
    have hzero : volume (Ioo (0 : ℝ) q) = 0 :=
      (hb.mono hsub).measure_zero _
    rw [Real.volume_Ioo,sub_zero,ENNReal.ofReal_eq_zero] at hzero
    exact (not_le_of_gt hq) hzero
  obtain ⟨o,ho,hn⟩ := Set.not_subset.mp hn
  refine ⟨o,ho,fun k hk => hn ?_⟩
  exact ⟨(o+(k : ℝ)*q,k),⟨hk,Set.mem_univ _⟩,by simp⟩

/-- A common shift avoids all atoms, for countably many real marginal laws. -/
theorem exists_atom_free_offset {L : Type*} [Countable L]
    (μ : L → Measure ℝ) [∀ l, SFinite (μ l)]
    (q : ℝ) (hq : 0 < q) :
    ∃ o ∈ Ioo (0 : ℝ) q, ∀ (l : L) (k : ℤ), μ l {o+(k : ℝ)*q} = 0 := by
  let A := ⋃ l, {x : ℝ | 0 < μ l {x}}
  have hA : A.Countable := Set.countable_iUnion (fun l => countable_atoms (μ l))
  obtain ⟨o,ho,hgood⟩ := exists_offset_avoiding q hq A hA
  refine ⟨o,ho,fun l k => ?_⟩
  by_contra hn
  exact hgood k (Set.mem_iUnion.mpr ⟨l,pos_iff_ne_zero.mpr hn⟩)

/-- One may additionally move any clipping threshold inside an arbitrarily
small positive interval to avoid all atoms of the norm law. -/
theorem exists_atom_free_threshold {L : Type*} [Countable L]
    (μ : L → Measure ℝ) [∀ l, SFinite (μ l)]
    (a b : ℝ) (hab : a < b) :
    ∃ t ∈ Ioo a b, ∀ l : L, μ l {t} = 0 := by
  let A := ⋃ l, {x : ℝ | 0 < μ l {x}}
  have hA : A.Countable := Set.countable_iUnion (fun l => countable_atoms (μ l))
  have hn : ¬ Ioo a b ⊆ A := by
    intro hsub
    have hzero : volume (Ioo a b) = 0 := (hA.mono hsub).measure_zero _
    rw [Real.volume_Ioo,ENNReal.ofReal_eq_zero] at hzero
    linarith
  obtain ⟨t,ht,htA⟩ := Set.not_subset.mp hn
  refine ⟨t,ht,fun l => ?_⟩
  by_contra h
  exact htA (Set.mem_iUnion.mpr ⟨l,pos_iff_ne_zero.mpr h⟩)

/-- Away from cell endpoints, a shifted-grid label is locally constant. -/
theorem shifted_floor_locally_constant (o q x : ℝ) (hq : 0 < q)
    (hx : ∀ k : ℤ, x ≠ o+(k : ℝ)*q) :
    ∃ e > 0, ∀ y : ℝ, |y-x| < e → ⌊(y-o)/q⌋ = ⌊(x-o)/q⌋ := by
  let k : ℤ := ⌊(x-o)/q⌋
  have h₀ : o+(k : ℝ)*q < x := by
    have hle := (le_div_iff₀ hq).mp (Int.floor_le ((x-o)/q))
    exact lt_of_le_of_ne (by linarith) (Ne.symm (hx k))
  have h₁ : x < o+((k : ℝ)+1)*q := by
    have hlt := (div_lt_iff₀ hq).mp (Int.lt_floor_add_one ((x-o)/q))
    exact (sub_lt_iff_lt_add').mp hlt
  let e := min (x-(o+(k : ℝ)*q)) (o+((k : ℝ)+1)*q-x)
  have he : 0 < e := lt_min (sub_pos.mpr h₀) (sub_pos.mpr h₁)
  refine ⟨e,he,fun y h => ?_⟩
  have h' := abs_lt.mp h
  have hL : e ≤ x-(o+(k : ℝ)*q) := min_le_left _ _
  have hR : e ≤ o+((k : ℝ)+1)*q-x := min_le_right _ _
  change ⌊(y-o)/q⌋ = k
  exact Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hq).mpr (by linarith),
    (div_lt_iff₀ hq).mpr (by linarith)⟩

#print axioms exists_atom_free_offset
#print axioms exists_atom_free_threshold
#print axioms shifted_floor_locally_constant
end Green17.AtomFreeGrid
