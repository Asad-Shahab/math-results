module
public import Green17.NoiseCollisionBound

/-! Transfer finite small-set expansion to collisions of any integer hash. -/
public section
open scoped BigOperators
namespace Green17
namespace HashBucketPartition
open Classical

variable {X K : Type*} [Fintype X] [DecidableEq K]

@[expose] noncomputable def bucket (f : X → K) (k : K) : Finset X :=
  Finset.univ.filter (fun x => f x = k)

theorem bucket_mass_sum (μ : X → ℝ) (f : X → K) :
    (∑ k ∈ Finset.univ.image f, finiteSubsetMass μ (bucket f k)) = ∑ x, μ x := by
  simp only [finiteSubsetMass, bucket, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (f x)]
  · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

theorem pair_collision_mass_sum (ν : X × X → ℝ) (f : X → K) :
    (∑ k ∈ Finset.univ.image f,
      finitePairEventMass ν (fun q => q.1 ∈ bucket f k ∧ q.2 ∈ bucket f k)) =
      finitePairEventMass ν (fun q => f q.1 = f q.2) := by
  simp only [finitePairEventMass]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  by_cases h : f q.1 = f q.2
  · rw [ite_eq_left h, Finset.sum_eq_single (f q.1)]
    · simp [bucket,h]
    · intro k _ hk
      simp [bucket, Ne.symm hk]
    · simp
  · rw [ite_eq_right h, Finset.sum_eq_zero]
    intro k _
    have hh : ¬ (f q.1 = k ∧ f q.2 = k) := fun ⟨h1,h2⟩ => h (h1.trans h2.symm)
    simp [bucket,hh]

theorem independent_bucket_mass (μ : X → ℝ) (A : Finset X) :
    finitePairEventMass (fun q : X × X => μ q.1 * μ q.2) (fun q => q.1 ∈ A ∧ q.2 ∈ A) =
      (finiteSubsetMass μ A)^2 := by
  simp only [finitePairEventMass, Fintype.sum_prod_type, finiteSubsetMass, pow_two,
    Finset.sum_mul_sum]
  have hh (x y : X) : (if x ∈ A ∧ y ∈ A then μ x * μ y else 0) =
      (if x ∈ A then μ x else 0) * (if y ∈ A then μ y else 0) := by
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [hx,hy]
  simp_rw [hh]
  rw [← Finset.sum_mul_sum, ← Finset.sum_filter, ← Finset.sum_mul_sum]
  simp

/-- Any partition into hash buckets inherits the low-degree collision bound.
No finite ambient codomain is needed because only finitely many values occur. -/
theorem collision_bound_of_bucket_bound (μ : X → ℝ) (ν : X × X → ℝ)
    (f : X → K) (C r : ℝ) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hμ : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x ≤ 1)
    (hlocal : ∀ A : Finset X,
      finitePairEventMass ν (fun q => q.1 ∈ A ∧ q.2 ∈ A) ≤
        C * finiteSubsetMass μ A * √(finiteSubsetMass μ A) + r * finiteSubsetMass μ A) :
    finitePairEventMass ν (fun q => f q.1 = f q.2) ≤
      C * √(√(finitePairEventMass (fun q : X × X => μ q.1 * μ q.2)
        (fun q => f q.1 = f q.2))) + r := by
  let T := Finset.univ.image f
  let p (k : K) := finiteSubsetMass μ (bucket f k)
  let q (k : K) := finitePairEventMass ν (fun x => x.1 ∈ bucket f k ∧ x.2 ∈ bucket f k)
  have hp : ∀ k, 0 ≤ p k := fun k => Finset.sum_nonneg fun x _ => hμ x
  have hsum : ∑ k : ↥T, p k ≤ 1 := by
    rw [Finset.sum_coe_sort]
    exact (bucket_mass_sum μ f).le.trans hμ1
  have h := noisy_collision_le_independent (fun k : ↥T => p k) (fun k : ↥T => q k)
    C r hC hr (fun k => hp k) hsum (fun k => hlocal (bucket f k))
  have htc : (∑ k : ↥T, (p k)^2) = ∑ k ∈ T, (p k)^2 := Finset.sum_coe_sort T (fun k => (p k)^2)
  rw [Finset.sum_coe_sort, htc] at h
  change (∑ k ∈ T, q k) ≤ C * √(√(∑ k ∈ T, (p k)^2)) + r at h
  have hq : (∑ k ∈ T, q k) = _ := pair_collision_mass_sum ν f
  have hps : (∑ k ∈ T, (p k)^2) =
      finitePairEventMass (fun x : X × X => μ x.1 * μ x.2) (fun x => f x.1 = f x.2) := by
    simp_rw [p, ← independent_bucket_mass μ]
    exact pair_collision_mass_sum _ f
  rwa [hq,hps] at h

#print axioms collision_bound_of_bucket_bound
end HashBucketPartition
end Green17
