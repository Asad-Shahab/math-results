module
public import Green17.RawResidualProjection
public import Mathlib.Analysis.InnerProductSpace.l2Space

public section
open Filter
open scoped Topology InnerProductSpace
namespace Green17.PhaseHaar

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (v : I → E)

local notation "S" => (Submodule.span ℝ (Set.range v))
local notation "L" => (Submodule.topologicalClosure (Submodule.span ℝ (Set.range v)))

/-- Expansion in the orthonormal raw basis inside its closed span. -/
theorem rawClosedSpan_hasSum (hv : Orthonormal ℝ v) (z : E) :
    HasSum (fun j => ⟪v j,z⟫_ℝ • v j) ((L).starProjection z) := by
  let x (j : I) : L := ⟨v j,Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨j,rfl⟩)⟩
  have hx : Orthonormal ℝ x :=
    (Submodule.subtypeₗᵢ L).orthonormal_comp_iff.1 hv
  have h0 : (Submodule.span ℝ (Set.range x))ᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro u hu
    have hu' (j : I) : ⟪v j,(u:E)⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hu (x j) (Submodule.subset_span ⟨j,rfl⟩)
    have ho : (u:E) ∈ Sᗮ := by
      rw [Submodule.mem_orthogonal]
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy => obtain ⟨j,rfl⟩ := hy; exact hu' j
      | zero => simp
      | add a b _ _ ha hb => simp [inner_add_left,ha,hb]
      | smul a b _ hb => simp [real_inner_smul_left,hb]
    have hh : (u:E) ∈ Lᗮ := (Submodule.orthogonal_closure S).symm ▸ ho
    have hself := (Submodule.mem_orthogonal _ _).mp hh (u:E) u.property
    rw [Submodule.mem_bot]
    exact Subtype.ext (inner_self_eq_zero.mp hself)
  let b := HilbertBasis.mkOfOrthogonalEqBot hx h0
  have hb (j : I) : (b j : L) = x j := congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hx h0) j
  have hsum := (b.hasSum_orthogonalProjectionOnto z).mapL (L).subtypeL
  simpa only [hb,Submodule.subtypeL_apply,Submodule.coe_smul,Submodule.starProjection_apply,x] using hsum

/-- Raw coordinates known to be orthogonal to the observed vector can be
omitted from its projected expansion, including a whole finite prefix. -/
theorem rawClosedSpan_hasSum_subtype (hv : Orthonormal ℝ v) (z : E)
    (Q : I → Prop) [DecidablePred Q] (hQ : ∀ j, ¬Q j → ⟪v j,z⟫_ℝ = 0) :
    HasSum (fun j => if Q j then ⟪v j,z⟫_ℝ • v j else 0) ((L).starProjection z) := by
  classical
  have he : (fun j => if Q j then ⟪v j,z⟫_ℝ • v j else 0) = fun j => ⟪v j,z⟫_ℝ • v j := by
    funext j
    by_cases h : Q j <;> simp [h,hQ]
  rw [he]
  exact rawClosedSpan_hasSum v hv z

#print axioms rawClosedSpan_hasSum
#print axioms rawClosedSpan_hasSum_subtype
end Green17.PhaseHaar
