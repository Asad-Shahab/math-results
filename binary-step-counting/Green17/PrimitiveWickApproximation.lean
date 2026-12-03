module
public import Green17.PrimitiveListProducts

public section
open MeasureTheory Filter WithLp
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos
open HermiteProduct

variable {I J : Type*}
variable (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]

/-- The recursively defined covariance-Wick polynomial evaluated on the
represented primitive random variables approaches the true top Wick word
in L². Arbitrary lists may repeat primitives or mix physical degrees. -/
theorem primitiveWickPolynomial_approx
    (U : Ultrafilter I) (D : J → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (L : List J) :
    ∃ F : (i : I) → (ιs i → ℝ) →₂[std (ιs i)] ℝ,
      UniformlyGraded ιs F ∧
      (∀ i, (F i : (ιs i → ℝ) → ℝ) =ᵐ[std (ιs i)] fun x =>
        covarianceWick (primitiveListCovariance ιs U D B)
          (fun j => chaos ((B j).val i).val.ofLp x) L) ∧
      Tendsto (fun i => ‖F i - canonicalListWickL2 D (fun j => ((B j).val i).val.ofLp) L‖)
        (U : Filter I) (𝓝 0) := by
  classical
  cases L with
  | nil =>
    let W := fun i : I => canonicalListWickL2 D (fun j => ((B j).val i).val.ofLp) []
    refine ⟨W, UniformlyGraded.single ιs _, fun i => ?_, ?_⟩
    · simp only [covarianceWick_nil]
      exact canonicalListWick_nil_ae D (ιs i) _
    · simp only [W, sub_self, norm_zero]
      exact tendsto_const_nhds
  | cons a L =>
    let K (j : Fin L.length) := primitiveListCovariance ιs U D B a (L.get j)
    let W (l : List J) (i : I) := canonicalListWickL2 D (fun j => ((B j).val i).val.ofLp) l
    let Z (i : I) := chaosL2 ((B a).val i).val.ofLp
    obtain ⟨F,hF,haeF,hlimF⟩ := primitiveWickPolynomial_approx U D hD B hB L
    have hdels (j : Fin L.length) := primitiveWickPolynomial_approx U D hD B hB
      (L.eraseIdx j.val)
    choose Fs hFs haeFs hlimFs using hdels
    have hZ : UniformlyGraded ιs Z := UniformlyGraded.single ιs _
    have hW : UniformlyGraded ιs (W L) := UniformlyGraded.single ιs _
    obtain ⟨P,hP,haeP⟩ := UniformlyGraded.exists_mul ιs hF hZ
    let Y := fun i => primitiveListProduct ιs D B a L i
    have hy (i : I) : (Y i : (ιs i → ℝ) → ℝ) =ᵐ[std (ιs i)] fun x =>
      (W L i : (ιs i → ℝ) → ℝ) x * (Z i : (ιs i → ℝ) → ℝ) x :=
      primitiveListProduct_ae ιs D B a L i
    obtain ⟨C,hC⟩ := (B a).property
    have hbound : ∀ᶠ i in (U : Filter I), ‖Z i‖ ≤ Real.sqrt ((D a).factorial : ℝ)*max C 0 :=
      Filter.Eventually.of_forall fun i => (norm_chaosL2_le _).trans
        (mul_le_mul_of_nonneg_left (by
          rw [wordNorm_eq_toLp_norm]
          exact (hC i).trans (le_max_left _ _)) (Real.sqrt_nonneg _))
    have hPY := UniformlyGraded.tendsto_mul_error ιs hF hW hZ hlimF
      (by positivity) hbound haeP hy
    have hrec := primitiveListProduct_step ιs U D hD B hB a L
    let Q := fun i => P i - ∑ j : Fin L.length, K j • Fs j i
    have hQ : UniformlyGraded ιs Q := by
      apply UniformlyGraded.sub ιs hP
      apply UniformlyGraded.finsetSum ιs Finset.univ
      intro j _
      exact UniformlyGraded.smul ιs (fun _ => K j) (hFs j)
    refine ⟨Q,hQ,?_,?_⟩
    · intro i
      let vf := fun x : ιs i → ℝ => fun j => chaos ((B j).val i).val.ofLp x
      have hs (j : Fin L.length) :
          ((K j • Fs j i : (ιs i → ℝ) →₂[std (ιs i)] ℝ) : (ιs i → ℝ) → ℝ)
            =ᵐ[std (ιs i)] fun x =>
              K j * covarianceWick (primitiveListCovariance ιs U D B) (vf x) (L.eraseIdx j.val) := by
        filter_upwards [Lp.coeFn_smul (K j) (Fs j i), haeFs j i] with x hz hx
        rw [hz, Pi.smul_apply, hx]
        rfl
      have ht := (Lp.coeFn_finsetSum Finset.univ (fun j : Fin L.length => K j • Fs j i)).trans
        (eventuallyEq_sum (fun j _ => hs j))
      filter_upwards [Lp.coeFn_sub (P i) (∑ j : Fin L.length, K j • Fs j i), ht,
        haeP i, haeF i, chaosL2_coefficients_ae ((B a).val i).val.ofLp]
        with x hsub hsum hp hf hz
      change ((P i - ∑ j : Fin L.length, K j • Fs j i : (ιs i → ℝ) →₂[std (ιs i)] ℝ) :
        (ιs i → ℝ) → ℝ) x = _
      rw [hsub, Pi.sub_apply, hp, hsum, hf, hz, covarianceWick_cons,
        Finset.sum_apply, mul_comm]
    · have hsmall (j : Fin L.length) : Tendsto
          (fun i => ‖K j • (W (L.eraseIdx j.val) i - Fs j i)‖) (U : Filter I) (𝓝 0) := by
        simpa only [norm_smul, norm_sub_rev, mul_zero, W] using
          (hlimFs j).const_mul ‖K j‖
      have hsum : Tendsto (fun i => ∑ j : Fin L.length,
        ‖K j • (W (L.eraseIdx j.val) i - Fs j i)‖) (U : Filter I) (𝓝 0) := by
        simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun j _ => hsmall j)
      have htot := (hPY.add hrec).add hsum
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
        (by simpa only [zero_add] using htot)
      exact Filter.Eventually.of_forall fun i => by
        let S := ∑ j : Fin L.length, K j • W (L.eraseIdx j.val) i
        let R := ∑ j : Fin L.length, K j • (W (L.eraseIdx j.val) i - Fs j i)
        let G := W (a::L) i
        have he : Q i - G = ((P i - Y i) + (Y i - (G+S))) + R := by
          dsimp only [Q,S,R]
          simp only [smul_sub, Finset.sum_sub_distrib]
          abel
        change ‖Q i - G‖ ≤ (‖P i - Y i‖ + ‖Y i - (G+S)‖) +
          ∑ j : Fin L.length, ‖K j • (W (L.eraseIdx j.val) i - Fs j i)‖
        rw [he]
        exact (norm_add_le _ _).trans <| add_le_add (norm_add_le _ _) (norm_sum_le _ _)
termination_by L.length
decreasing_by
  all_goals simp only [List.length_cons, List.length_eraseIdx]
  all_goals first | omega | (split <;> omega)

#print axioms primitiveWickPolynomial_approx
end Green17.SymmetricChaos
