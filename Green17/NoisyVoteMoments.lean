module
public import Green17.ProductVoteMoments
public import Green17.BiasedVotePath

/-! Exact vote-mask marginals under the biased resampling product law. -/
public section
open scoped BigOperators
namespace Green17
namespace NoisyVoteMoments
open VotingBessel ProductVoteMoments

@[expose] noncomputable def noisyMaskMass {I : Type*} [Fintype I]
    (p ell : ℝ) (a x : I → Bool) : ℝ :=
  wordMass (fun i => bitNoiseKernel p ell (a i)) x

@[expose] noncomputable def noisyBitMean {I : Type*}
    (p ell : ℝ) (a : I → Bool) (i : I) : ℝ := bitNoiseKernel p ell (a i) true

@[expose] def noisyIntersection {I : Type*} (i : I) (x : (I → Bool) × (I → Bool)) : Bool :=
  x.1 i && x.2 i

@[expose] noncomputable def noisyIntersectionMass {I : Type*} [Fintype I]
    (p ell : ℝ) (a a' : I → Bool) (x : (I → Bool) × (I → Bool)) : ℝ :=
  noisyMaskMass p ell a x.1 * noisyMaskMass p ell a' x.2

theorem noisyBitMean_mem {I : Type*} (p ell : ℝ) (a : I → Bool) (i : I)
    (hp : 0 < p) (hp1 : p < 1) (he : 0 ≤ ell) (he1 : ell < 1) :
    0 < (1-ell)*p ∧ (1-ell)*p ≤ noisyBitMean p ell a i ∧
    noisyBitMean p ell a i ≤ 1-(1-ell)*(1-p) ∧ 1-(1-ell)*(1-p) < 1 := by
  have h := mul_pos (sub_pos.mpr he1) (sub_pos.mpr hp1)
  refine ⟨mul_pos (sub_pos.mpr he1) hp,?_,?_,by linarith⟩
  · unfold noisyBitMean bitNoiseKernel
    simp only [bernoulliBitMass,ite_true]
    split <;> linarith
  · unfold noisyBitMean bitNoiseKernel
    simp only [bernoulliBitMass,ite_true]
    split <;> nlinarith

theorem noisyMaskMass_nonneg {I : Type*} [Fintype I]
    (p ell : ℝ) (a x : I → Bool)
    (hp : 0 < p) (hp1 : p < 1) (he : 0 ≤ ell) (he1 : ell < 1) :
    0 ≤ noisyMaskMass p ell a x :=
  wordMass_nonneg _ (fun i b => (biasedBit_kernel_pos p ell hp hp1 he he1 (a i) b).le) x

theorem noisyMaskMass_total {I : Type*} [Fintype I] [DecidableEq I]
    (p ell : ℝ) (a : I → Bool) :
    ∑ x, noisyMaskMass p ell a x = 1 :=
  wordMass_total _ (fun i => biasedBit_kernel_total p ell (a i))

theorem noisyMask_bit_mean {I : Type*} [Fintype I] [DecidableEq I]
    (p ell : ℝ) (a : I → Bool) (i : I) :
    avg (noisyMaskMass p ell a) (bit (fun i (x : I → Bool) => x i) i) = noisyBitMean p ell a i := by
  change avg (wordMass (fun j => bitNoiseKernel p ell (a j))) (bit (bits (fun _ b => b)) i) = _
  simpa only [noisyBitMean,Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,
    mul_one,mul_zero,add_zero] using bit_mean (fun j => bitNoiseKernel p ell (a j)) (fun _ b => b)
      (fun j => biasedBit_kernel_total p ell (a j)) i

theorem noisyMask_bit_pair_mean {I : Type*} [Fintype I] [DecidableEq I]
    (p ell : ℝ) (a : I → Bool) (i j : I) (hij : i ≠ j) :
    avg (noisyMaskMass p ell a) (fun x =>
      bit (fun i (x : I → Bool) => x i) i x * bit (fun i (x : I → Bool) => x i) j x) =
      noisyBitMean p ell a i * noisyBitMean p ell a j := by
  change avg (wordMass (fun j => bitNoiseKernel p ell (a j))) (fun x =>
    bit (bits (fun _ b => b)) i x * bit (bits (fun _ b => b)) j x) = _
  simpa only [noisyBitMean,Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,
    mul_one,mul_zero,add_zero] using bit_pair_mean (fun j => bitNoiseKernel p ell (a j)) (fun _ b => b)
      (fun j => biasedBit_kernel_total p ell (a j)) i j hij

theorem noisyIntersectionMass_nonneg {I : Type*} [Fintype I]
    (p ell : ℝ) (a a' : I → Bool) (x : (I → Bool) × (I → Bool))
    (hp : 0 < p) (hp1 : p < 1) (he : 0 ≤ ell) (he1 : ell < 1) :
    0 ≤ noisyIntersectionMass p ell a a' x :=
  mul_nonneg (noisyMaskMass_nonneg p ell a _ hp hp1 he he1)
    (noisyMaskMass_nonneg p ell a' _ hp hp1 he he1)

theorem noisyIntersectionMass_total {I : Type*} [Fintype I] [DecidableEq I]
    (p ell : ℝ) (a a' : I → Bool) :
    ∑ x, noisyIntersectionMass p ell a a' x = 1 := by
  simp [noisyIntersectionMass,Fintype.sum_prod_type,← Finset.mul_sum,noisyMaskMass_total]

private def pairEquiv (I : Type*) :
    ((I → Bool) × (I → Bool)) ≃ (I → Bool × Bool) where
  toFun x i := (x.1 i,x.2 i)
  invFun x := (fun i => (x i).1,fun i => (x i).2)
  left_inv _ := rfl
  right_inv _ := funext fun _ => Prod.eta _

private noncomputable def localPair {I : Type*} (p ell : ℝ) (a a' : I → Bool)
    (i : I) (x : Bool × Bool) : ℝ :=
  bitNoiseKernel p ell (a i) x.1 * bitNoiseKernel p ell (a' i) x.2

private theorem localPair_total {I : Type*} (p ell : ℝ) (a a' : I → Bool) (i : I) :
    ∑ x, localPair p ell a a' i x = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [localPair,← Finset.mul_sum,biasedBit_kernel_total,mul_one]

private theorem localPair_bit_mean {I : Type*} (p ell : ℝ) (a a' : I → Bool) (i : I) :
    (∑ x : Bool × Bool, localPair p ell a a' i x * (if x.1 && x.2 then 1 else 0)) =
      noisyBitMean p ell a i * noisyBitMean p ell a' i := by
  rw [Fintype.sum_prod_type]
  simp [localPair,noisyBitMean]

private theorem intersection_avg_reindex {I : Type*} [Fintype I] [DecidableEq I]
    (p ell : ℝ) (a a' : I → Bool) (F : (I → Bool × Bool) → ℝ) :
    avg (noisyIntersectionMass p ell a a') (fun x => F (pairEquiv I x)) =
      avg (wordMass (localPair p ell a a')) F := by
  unfold avg
  apply Fintype.sum_equiv (pairEquiv I)
  intro x
  change noisyIntersectionMass p ell a a' x * F (pairEquiv I x) =
    (∏ i, bitNoiseKernel p ell (a i) (x.1 i) * bitNoiseKernel p ell (a' i) (x.2 i)) * F (pairEquiv I x)
  rw [Finset.prod_mul_distrib]
  rfl

theorem noisyIntersection_bit_mean {I : Type*} [Fintype I] [DecidableEq I]
    (p ell : ℝ) (a a' : I → Bool) (i : I) :
    avg (noisyIntersectionMass p ell a a') (bit noisyIntersection i) =
      noisyBitMean p ell a i * noisyBitMean p ell a' i := by
  rw [show bit noisyIntersection i = fun x => bit (bits (fun _ (b : Bool × Bool) => b.1 && b.2)) i
      (pairEquiv I x) from rfl,
    intersection_avg_reindex,bit_mean _ _ (localPair_total p ell a a') i,localPair_bit_mean]

theorem noisyIntersection_bit_pair_mean {I : Type*} [Fintype I] [DecidableEq I]
    (p ell : ℝ) (a a' : I → Bool) (i j : I) (hij : i ≠ j) :
    avg (noisyIntersectionMass p ell a a') (fun x => bit noisyIntersection i x * bit noisyIntersection j x) =
      (noisyBitMean p ell a i * noisyBitMean p ell a' i) *
      (noisyBitMean p ell a j * noisyBitMean p ell a' j) := by
  let b ( _ : I) (b : Bool × Bool) := b.1 && b.2
  change avg (noisyIntersectionMass p ell a a') (fun x =>
    (fun z => bit (bits b) i z * bit (bits b) j z) (pairEquiv I x)) = _
  rw [intersection_avg_reindex p ell a a' (fun z => bit (bits b) i z * bit (bits b) j z),
    bit_pair_mean _ _ (localPair_total p ell a a') i j hij]
  simp only [b,localPair_bit_mean]

theorem noisyIntersectionMean_mem {I : Type*} (p ell : ℝ) (a a' : I → Bool) (i : I)
    (hp : 0 < p) (hp1 : p < 1) (he : 0 ≤ ell) (he1 : ell < 1) :
    0 < ((1-ell)*p)^2 ∧ ((1-ell)*p)^2 ≤ noisyBitMean p ell a i * noisyBitMean p ell a' i ∧
    noisyBitMean p ell a i * noisyBitMean p ell a' i < 1 := by
  obtain ⟨h0,h1,h2,h3⟩ := noisyBitMean_mem p ell a i hp hp1 he he1
  obtain ⟨_,h1',h2',h3'⟩ := noisyBitMean_mem p ell a' i hp hp1 he he1
  refine ⟨sq_pos_of_pos h0,?_,?_⟩
  · rw [pow_two]
    exact mul_le_mul h1 h1' h0.le (h0.le.trans h1)
  · exact (mul_le_of_le_one_right (h0.le.trans h1) ((h2'.trans_lt h3').le)).trans_lt (h2.trans_lt h3)

end NoisyVoteMoments
end Green17
