module
public import Green17.ReducingPrefix

public section
open Set
open scoped InnerProductSpace
namespace Green17.ReducingPrefix

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

@[expose] noncomputable def sixOrbitPrefix (T : H →L[ℝ] H) (v : ℕ → H) (n : ℕ) :
    Submodule ℝ H :=
  Submodule.span ℝ (Set.range fun a : Fin n × Fin 6 => (T ^ a.2.val) (v a.1.val))

theorem sixOrbitPrefix_finite (T : H →L[ℝ] H) (v : ℕ → H) (n : ℕ) :
    FiniteDimensional ℝ (sixOrbitPrefix T v n) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

theorem sixOrbitPrefix_mem_base (T : H →L[ℝ] H) (v : ℕ → H) (n : ℕ)
    (i : Fin n) : v i.val ∈ sixOrbitPrefix T v n := by
  unfold sixOrbitPrefix
  apply Submodule.subset_span
  exact ⟨(i,0),by simp⟩

theorem sixOrbitPrefix_invariant (T : H →L[ℝ] H) (hT : T^6 = 1)
    (v : ℕ → H) (n : ℕ) (x : H) (hx : x ∈ sixOrbitPrefix T v n) :
    T x ∈ sixOrbitPrefix T v n := by
  unfold sixOrbitPrefix at hx ⊢
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨i,k⟩,rfl⟩ := hz
    apply Submodule.subset_span
    have he : T ((T ^ k.val) (v i.val)) = (T^(k.val+1)) (v i.val) := by
      rw [pow_succ']
      rfl
    by_cases h : k.val+1 < 6
    · exact ⟨(i,⟨k.val+1,h⟩),he.symm⟩
    · have hk : k.val+1=6 := by omega
      refine ⟨(i,0),?_⟩
      rw [he,hk,hT]
      simp
  | zero => simpa only [map_zero] using (Submodule.zero_mem _)
  | add x y _ _ hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
  | smul a x _ hx => simpa only [map_smul] using Submodule.smul_mem _ a hx

theorem sixOrbitPrefix_pow_invariant (T : H →L[ℝ] H) (hT : T^6 = 1)
    (v : ℕ → H) (n k : ℕ) (x : H) (hx : x ∈ sixOrbitPrefix T v n) :
    (T^k) x ∈ sixOrbitPrefix T v n := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ']
    exact sixOrbitPrefix_invariant T hT v n _ ih

/-- Six powers per vector suffice to separate the prefix and tail for every
power, in both directions, when the adjoint is the inverse rotation. -/
theorem sixOrbitPrefix_cross_zero (T : H →L[ℝ] H) (hT : T^6 = 1) (hAdj : T.adjoint = T^5)
    (v : ℕ → H) (n k : ℕ) (x y : H)
    (hx : x ∈ sixOrbitPrefix T v n) (hy : y ∈ (sixOrbitPrefix T v n)ᗮ) :
    ⟪x,(T^k) y⟫_ℝ = 0 ∧ ⟪y,(T^k) x⟫_ℝ = 0 := by
  let P := sixOrbitPrefix T v n
  have hadj (z : H) (hz : z ∈ P) : (T^k).adjoint z ∈ P := by
    rw [show (T^k).adjoint = (T.adjoint)^k by
      change star (T^k) = (star T)^k
      exact star_pow T k,
      hAdj, ← pow_mul]
    exact sixOrbitPrefix_pow_invariant T hT v n _ z hz
  exact ⟨(P.mem_orthogonal _).1 (orthogonal_invariant_of_adjoint P _ hadj y hy) x hx,
    (P.mem_orthogonal' _).1 hy _ (sixOrbitPrefix_pow_invariant T hT v n k x hx)⟩

#print axioms sixOrbitPrefix_cross_zero
end Green17.ReducingPrefix
