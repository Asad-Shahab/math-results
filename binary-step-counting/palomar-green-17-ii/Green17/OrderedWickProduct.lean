module
public import Green17.OrderedWickBlock

public section
open scoped BigOperators
namespace Green17.SymmetricChaos
open HermiteProduct WickContraction
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev AllBlocks (d e : ℕ) :=
  Σ a : Multi ι d, Σ b : Multi ι e, Pattern a.val b.val

@[expose] def blockOrder {d e : ℕ} (y : AllBlocks (ι := ι) d e) :
    Fin (min d e+1) := ⟨order y.2.2, by
  have h := order_bounds y.2.2
  have hd : degree y.1.val = d := profile_total y.1
  have he : degree y.2.1.val = e := profile_total y.2.1
  rw [hd, he] at h
  exact Nat.lt_succ_iff.mpr h⟩

@[expose] noncomputable def blockValue {d e : ℕ}
    (A : (Fin d → ι) → ℝ) (B : (Fin e → ι) → ℝ) (x : ι → ℝ)
    (y : AllBlocks (ι := ι) d e) : ℝ :=
  amplitude A y.1 * amplitude B y.2.1 * (ways y.2.2 : ℝ) * raw (residual y.2.2) x

@[expose] noncomputable def blockAt {d e : ℕ}
    (A : (Fin d → ι) → ℝ) (B : (Fin e → ι) → ℝ) (x : ι → ℝ) (r : Fin (min d e+1)) : ℝ :=
  ∑ y : {y : AllBlocks (ι := ι) d e // blockOrder y = r}, blockValue A B x y.val

theorem chaos_mul_all {d e : ℕ} (A : (Fin d → ι) → ℝ) (B : (Fin e → ι) → ℝ) (x : ι → ℝ) :
    chaos A x * chaos B x = ∑ y : AllBlocks (ι := ι) d e, blockValue A B x y := by
  rw [chaos_grouped, chaos_grouped, Finset.sum_mul, Fintype.sum_sigma]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.mul_sum, Fintype.sum_sigma]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  calc
    _ = (amplitude A a * amplitude B b) * (raw a.val x * raw b.val x) := by ring
    _ = _ := by rw [raw_mul, Finset.mul_sum]; simp only [blockValue, mul_assoc]

theorem chaos_mul_sum_blockAt {d e : ℕ}
    (A : (Fin d → ι) → ℝ) (B : (Fin e → ι) → ℝ) (x : ι → ℝ) :
    chaos A x * chaos B x = ∑ r, blockAt A B x r := by
  rw [chaos_mul_all]
  trans ∑ z : Σ r : Fin (min d e+1), {y : AllBlocks (ι := ι) d e // blockOrder y = r},
    blockValue A B x z.2.val
  · apply Fintype.sum_equiv (Equiv.sigmaFiberEquiv (blockOrder (ι := ι) (d := d) (e := e))).symm
    intro y
    rfl
  · exact Fintype.sum_sigma _

@[expose] def blockAtEquiv {p q r : ℕ} (h : r < min (p+r) (q+r)+1) :
    {y : AllBlocks (ι := ι) (p+r) (q+r) // blockOrder y = ⟨r,h⟩} ≃
    ProfileBlock (ι := ι) p q r where
  toFun y := ⟨y.val.1,y.val.2.1, ⟨y.val.2.2, congrArg Fin.val y.property⟩⟩
  invFun y := ⟨⟨y.1,y.2.1,y.2.2.val⟩, Fin.ext y.2.2.property⟩
  left_inv y := by rcases y with ⟨⟨a,b,k⟩, h⟩; rfl
  right_inv y := by rcases y with ⟨a,b,⟨k,h⟩⟩; rfl

theorem blockAt_eq_wickBlock {p q r : ℕ} (h : r < min (p+r) (q+r)+1)
    (A : (Fin (p+r) → ι) → ℝ) (B : (Fin (q+r) → ι) → ℝ) (x : ι → ℝ) :
    blockAt A B x ⟨r,h⟩ = wickBlock A B x := by
  unfold blockAt wickBlock
  apply Fintype.sum_equiv (blockAtEquiv (ι := ι) h)
  intro y
  rfl

@[expose] def transportArray {d p : ℕ} (h : d = p) (A : (Fin d → ι) → ℝ) :
    (Fin p → ι) → ℝ := h ▸ A

omit [Fintype ι] [DecidableEq ι] in
theorem symmetric_transport {d p : ℕ} (h : d = p) {A : (Fin d → ι) → ℝ} (hA : Symmetric A) :
    Symmetric (transportArray h A) := by subst p; exact hA

theorem blockAt_eq_contract {d e p q : ℕ} (r : Fin (min d e+1))
    (hd : d = p+r.val) (he : e = q+r.val) {A : (Fin d → ι) → ℝ} {B : (Fin e → ι) → ℝ}
    (hA : Symmetric A) (hB : Symmetric B) (x : ι → ℝ) :
    blockAt A B x r = slotFactor p q r.val * chaos (contract (transportArray hd A) (transportArray he B)) x := by
  obtain ⟨r, hr⟩ := r
  change d = p+r at hd
  change e = q+r at he
  subst d
  subst e
  rw [blockAt_eq_wickBlock hr, wickBlock_eq_slotFactor_contract hA hB]
  rfl

theorem leftSize {d e : ℕ} (r : Fin (min d e+1)) : d = d-r.val+r.val :=
  (Nat.sub_add_cancel ((Nat.lt_succ_iff.mp r.isLt).trans (min_le_left ..))).symm

theorem rightSize {d e : ℕ} (r : Fin (min d e+1)) : e = e-r.val+r.val :=
  (Nat.sub_add_cancel ((Nat.lt_succ_iff.mp r.isLt).trans (min_le_right ..))).symm

theorem chaos_mul_contraction_sum {d e : ℕ}
    {A : (Fin d → ι) → ℝ} {B : (Fin e → ι) → ℝ} (hA : Symmetric A) (hB : Symmetric B) (x : ι → ℝ) :
    chaos A x * chaos B x =
      ∑ r : Fin (min d e+1), slotFactor (d-r.val) (e-r.val) r.val *
        chaos (contract (transportArray (leftSize r) A) (transportArray (rightSize r) B)) x := by
  rw [chaos_mul_sum_blockAt]
  exact Finset.sum_congr rfl (fun r _ => blockAt_eq_contract r (leftSize r) (rightSize r) hA hB x)

#print axioms chaos_mul_contraction_sum
end Green17.SymmetricChaos
