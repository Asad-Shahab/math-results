module
public import Green17.PhaseSplit
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Positivity

/-! Abstract additive characters into the unit circle separate points,
including on a quotient by the exact phase resonance subgroup. -/
public section
namespace Green17.PhaseHaar

theorem exists_character_ne_zero {A : Type*} [AddCommGroup A] (x : A) (hx : x ≠ 0) :
    ∃ f : A →+ UnitAddCircle, f x ≠ 0 := by
  let m := addOrderOf x
  let t : ℝ := if m = 0 then 1/2 else 1/(m : ℝ)
  have ht : t ∈ Set.Ico (0 : ℝ) 1 := by
    by_cases hm : m = 0
    · norm_num [t,hm]
    · have hm1 : m ≠ 1 := fun he => hx (by have h := addOrderOf_nsmul_eq_zero x; rw [show addOrderOf x = 1 from he, one_nsmul] at h; exact h)
      have hgt : 1 < m := by omega
      have hreal : (1 : ℝ) < m := by exact_mod_cast hgt
      simp only [t,ite_eq_right hm,Set.mem_Ico]
      exact ⟨by positivity,(div_lt_one (by linarith)).mpr hreal⟩
  have ht0 : t ≠ 0 := by
    unfold t
    split <;> positivity
  have htz : (t : UnitAddCircle) ≠ 0 := fun h =>
    ht0 ((AddCircle.coe_eq_zero_iff_of_mem_Ico ht).mp h)
  have hmt : (m : ℤ) • (t : UnitAddCircle) = 0 := by
    by_cases hm : m = 0
    · simp [hm]
    · have hz : (m : ℝ) ≠ 0 := by exact_mod_cast hm
      rw [← AddCircle.coe_zsmul, AddCircle.coe_eq_zero_iff]
      refine ⟨1,?_⟩
      simp [t,hm,zsmul_eq_mul,hz]
  let H := AddSubgroup.zmultiples x
  let e : ℤ →+ H := (zmultiplesHom A x).codRestrict H (fun n => ⟨n,rfl⟩)
  have he : Function.Surjective e := by
    rintro ⟨y,n,rfl⟩
    exact ⟨n,rfl⟩
  let g : ℤ →+ UnitAddCircle := zmultiplesHom UnitAddCircle (t : UnitAddCircle)
  have hk : e.ker ≤ g.ker := by
    intro n hn
    have hnx : n • x = 0 := congrArg Subtype.val hn
    obtain ⟨j,hj⟩ := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hnx
    change n • (t : UnitAddCircle) = 0
    rw [show n = (m : ℤ) * j from hj, mul_comm, mul_smul, hmt, smul_zero]
  let h := e.liftOfSurjective he ⟨g,hk⟩
  obtain ⟨f,hf⟩ := (Module.Baer.of_divisible UnitAddCircle).extension_property_addMonoidHom
    H.subtype Subtype.val_injective h
  refine ⟨f,?_⟩
  have hf1 := DFunLike.congr_fun hf (e 1)
  have hl : h (e 1) = g 1 := by simp [h]
  have h1 : ((e 1 : H) : A) = x := one_zsmul _ 
  change f ((e 1 : H) : A) = h (e 1) at hf1
  rw [h1,hl] at hf1
  exact hf1.trans_ne (by simpa [g] using htz)

theorem exists_quotient_character_separating {A : Type*} [AddCommGroup A]
    (R : AddSubgroup A) {x : A} (hx : x ∉ R) :
    ∃ f : A →+ UnitAddCircle, (∀ r ∈ R, f r = 0) ∧ f x ≠ 0 := by
  have hx' : (x : A ⧸ R) ≠ 0 := fun h => hx ((QuotientAddGroup.eq_zero_iff x).mp h)
  obtain ⟨f,hf⟩ := exists_character_ne_zero (x : A ⧸ R) hx'
  refine ⟨f.comp (QuotientAddGroup.mk' R), ?_, hf⟩
  intro r hr
  change f (r : A ⧸ R) = 0
  rw [(QuotientAddGroup.eq_zero_iff r).mpr hr,map_zero]

#print axioms exists_quotient_character_separating
end Green17.PhaseHaar
