module
public import Green17.TernaryProjectedMarginal

public section
open Filter MeasureTheory ProbabilityTheory Matrix WithLp
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.ReducingPrefix

variable {K : Type}
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
variable (D : K → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
variable (v : ∀ d, ℕ → GradeLimit (fun i => S i × Fin 2) U d) (m : ℕ → ℕ → ℕ)
variable (R : RoleProjectionData S U D A v m)

include hU in
theorem RoleProjectionData.size_zero_of_window_zero (n d : ℕ) (hm : m n d = 0) :
    R.size n d = 0 := by
  by_contra h
  let j : Fin (R.size n d) := ⟨0,Nat.pos_of_ne_zero h⟩
  have hM := R.head_mem n d j
  have he : ternaryRolePrefix S U d (v d) 0 = ⊥ := by
    unfold ternaryRolePrefix sixOrbitPrefix
    rw [Set.range_eq_empty,Submodule.span_empty]
  rw [hm,he,Submodule.mem_bot] at hM
  have H := R.head_normal n d j j
  rw [primitivePairCovariance_same_grade _ U d,hM,inner_zero_left,mul_zero,if_pos rfl] at H
  exact zero_ne_one H

abbrev RoleProjectedBoundedHead (n b : ℕ) :=
  Σ d : {d : Fin (b+1) // 0 < d.val}, Fin (R.size n d.val.val)

include hU in
/-- A finite grade cutoff exposes the entire projected head as one finite
alphabet, not just a selected subfamily. -/
theorem exists_projectedHead_finiteEquiv (n b : ℕ)
    (hb : ∀ d, b < d → m n d = 0) :
    ∃ e : RoleProjectedBoundedHead S U D A v m R n b ≃ RoleProjectedHead S U D A v m R n,
      ∀ j, (e j).1.val ≤ b := by
  classical
  let f (j : RoleProjectedBoundedHead S U D A v m R n b) :
      RoleProjectedHead S U D A v m R n := ⟨⟨j.1.val.val,j.1.property⟩,j.2⟩
  have hf : Function.Injective f := by
    rintro ⟨⟨⟨a,ha⟩,ha'⟩,i⟩ ⟨⟨⟨b,hb⟩,hb'⟩,j⟩ H
    have he : a = b := congrArg (fun q => q.1.val) H
    subst b
    have hj : i=j := by simpa only [f,Sigma.mk.inj_iff,heq_eq_eq,true_and] using H
    cases hj
    rfl
  have hs : Function.Surjective f := by
    rintro ⟨⟨d,hd⟩,j⟩
    have hdb : d ≤ b := by
      by_contra! hlt
      have hsz := RoleProjectionData.size_zero_of_window_zero S U hU D A v m R n d (hb d hlt)
      exact Fin.elim0 (Fin.cast hsz j)
    exact ⟨⟨⟨⟨d,Nat.lt_succ_of_le hdb⟩,hd⟩,j⟩,rfl⟩
  refine ⟨Equiv.ofBijective f ⟨hf,hs⟩,?_⟩
  intro j
  exact Nat.le_of_lt_succ j.1.val.isLt

#print axioms exists_projectedHead_finiteEquiv
end Green17.PhaseHaar
