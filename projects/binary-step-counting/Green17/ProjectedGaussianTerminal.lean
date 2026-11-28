module
public import Green17.ProjectedGaussianPath
public import Green17.TernaryProjectedPrefixHitting

public section
open MeasureTheory ProbabilityTheory Filter WithLp
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.PrefixHitting

variable {K : Type} [Encodable K]
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ)
variable (D : K → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
variable (R : RoleProjectionData S U D A (originalWindowGenerators S U D A) originalWindowSizes)

local notation "V" => originalWindowGenerators S U D A
local notation "W" => originalWindowSizes

/-- The law of any one normalized complete head is the same for all roles,
as a measure on the typed head coordinates. -/
theorem gaussianHeadPath_sameMarginal_at (hU : (U : Filter ℕ) ≤ atTop)
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : RoleProjectedMarginals S U D A V W R ν)
    (n : ℕ) (j l : Fin 3) :
    ((ν : Measure (ℕ → ℝ)).map (fun x => gaussianHeadPath S U D A V W R j x n)) =
      ((ν : Measure (ℕ → ℝ)).map (fun x => gaussianHeadPath S U D A V W R l x n)) := by
  classical
  obtain ⟨e,_⟩ := exists_projectedHead_finiteEquiv S U hU D A V W R n n (originalWindowSizes_cutoff n)
  let J := RoleProjectedBoundedHead S U D A V W R n n
  letI : Fintype J := inferInstance
  letI : DecidableEq J := Classical.decEq _
  let b (x : EuclideanSpace ℝ J) (a : RoleProjectedHead S U D A V W R n) := x (e.symm a)
  have hb : Measurable b := Measurable.of_eval fun a => (PiLp.continuous_apply _ _ _).measurable
  let Q (p : Fin 3) (x : ℕ → ℝ) : EuclideanSpace ℝ J :=
    toLp 2 (fun a => x (ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A V W R n (e a)) p))
  have hQ (p : Fin 3) : Measurable (Q p) :=
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_apply _)).measurable
  have he (p : Fin 3) : (fun x => gaussianHeadPath S U D A V W R p x n) = b ∘ Q p := by
    funext x a
    simp [b,Q,gaussianHeadPath]
  have hq (p : Fin 3) : (ν : Measure (ℕ → ℝ)).map (Q p) = stdGaussian (EuclideanSpace ℝ J) :=
    RoleProjectedCatalogue_finiteHead_roleLaw S U hU D A V W R ν hν n e.toEmbedding p
  rw [he j,he l,← Measure.map_map hb (hQ j),← Measure.map_map hb (hQ l),hq j,hq l]

/-- Realize the normalized Gaussian heads of all three roles as random
elements of the same exact exhausting path space, with one common marginal. -/
theorem exists_gaussianTerminal (hU : (U : Filter ℕ) ≤ atTop)
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : RoleProjectedMarginals S U D A V W R ν) :
    ∃ C : GaussianHeadCoefficients S U D A V W R,
    ∃ X : Fin 3 → (ℕ → ℝ) → GaussianCompatibleHeadPath S U D A V W R C,
      (∀ j, Measurable (X j)) ∧
      (∀ j, (Subtype.val ∘ X j) =ᵐ[(ν : Measure (ℕ → ℝ))] gaussianHeadPath S U D A V W R j) ∧
      ∀ j l, (ν : Measure (ℕ → ℝ)).map (X j) = (ν : Measure (ℕ → ℝ)).map (X l) := by
  obtain ⟨C,hC⟩ := exists_gaussianHeadPath_compatible S U D A V W R hU originalWindowSizes_mono ν hν
  let r := gaussianHeadTransition S U D A V W R C
  have hr := measurable_gaussianHeadTransition S U D A V W R C
  let z : compatibleHeadPaths r := ⟨fun _ _ => 0,fun n l h => by
    funext a
    simp [r,gaussianHeadTransition]⟩
  have H (j : Fin 3) := exists_compatibleHeadLift r hr (ν : Measure (ℕ → ℝ))
    (gaussianHeadPath S U D A V W R j) (measurable_gaussianHeadPath S U D A V W R j) z
    (hC.mono fun _ hx => hx j)
  choose X hX hXa using H
  refine ⟨C,X,hX,hXa,?_⟩
  intro j l
  have : IsProbabilityMeasure ((ν : Measure (ℕ → ℝ)).map (X j)) :=
    (Measure.isProbabilityMeasure_map_iff (hX j).aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure ((ν : Measure (ℕ → ℝ)).map (X l)) :=
    (Measure.isProbabilityMeasure_map_iff (hX l).aemeasurable).mpr inferInstance
  apply compatibleHead_measure_ext r hr
  intro n
  rw [Measure.map_map (measurable_compatibleHead r n) (hX j),
      Measure.map_map (measurable_compatibleHead r n) (hX l)]
  have HE (p : Fin 3) : compatibleHead r n ∘ X p =ᵐ[(ν : Measure (ℕ → ℝ))]
      (fun x => gaussianHeadPath S U D A V W R p x n) := (hXa p).mono fun _ hx => congrFun hx n
  rw [Measure.map_congr (HE j),Measure.map_congr (HE l)]
  exact gaussianHeadPath_sameMarginal_at S U D A R hU ν hν n j l

@[expose] noncomputable def gaussianTerminalOriginal (C : GaussianHeadCoefficients S U D A V W R) (hD : ∀ k, 0 < D k)
    (z : GaussianCompatibleHeadPath S U D A V W R C) (k : K) : ℝ :=
  let n := max (D k) (Encodable.encode k + 1)
  ∑ j, R.coeff n k j * z.val n ⟨⟨D k,hD k⟩,j⟩

theorem measurable_gaussianTerminalOriginal (C : GaussianHeadCoefficients S U D A V W R) (hD : ∀ k, 0 < D k) : Measurable (gaussianTerminalOriginal S U D A R C hD) := by
  apply Measurable.of_eval
  intro k
  unfold gaussianTerminalOriginal
  refine Finset.measurable_sum _ fun j _ => measurable_const.mul ?_
  exact (measurable_pi_apply (⟨⟨D k,hD k⟩,j⟩ : RoleProjectedHead S U D A V W R
      (max (D k) (Encodable.encode k + 1)))).comp
    (measurable_compatibleHead (gaussianHeadTransition S U D A V W R C) _)

@[expose] noncomputable def gaussianTerminalTail (C : GaussianHeadCoefficients S U D A V W R) (hD : ∀ k, 0 < D k) (n : ℕ)
    (z : GaussianCompatibleHeadPath S U D A V W R C) (k : K) : ℝ :=
  gaussianTerminalOriginal S U D A R C hD z k -
    ∑ j, R.coeff n k j * z.val n ⟨⟨D k,hD k⟩,j⟩

theorem measurable_gaussianTerminalTail (C : GaussianHeadCoefficients S U D A V W R) (hD : ∀ k, 0 < D k) (n : ℕ) :
    Measurable (gaussianTerminalTail S U D A R C hD n) := by
  apply Measurable.of_eval
  intro k
  refine ((measurable_pi_apply k).comp (measurable_gaussianTerminalOriginal S U D A R C hD)).sub ?_
  refine Finset.measurable_sum _ fun j _ => measurable_const.mul ?_
  exact (measurable_pi_apply (⟨⟨D k,hD k⟩,j⟩ : RoleProjectedHead S U D A V W R n)).comp
    (measurable_compatibleHead (gaussianHeadTransition S U D A V W R C) n)

theorem gaussianTerminalOriginal_actual (C : GaussianHeadCoefficients S U D A V W R) (hD : ∀ k, 0 < D k) (hU : (U : Filter ℕ) ≤ atTop)
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : RoleProjectedMarginals S U D A V W R ν)
    (j : Fin 3) (X : (ℕ → ℝ) → GaussianCompatibleHeadPath S U D A V W R C)
    (hX : (Subtype.val ∘ X) =ᵐ[(ν : Measure (ℕ → ℝ))] gaussianHeadPath S U D A V W R j) :
    ∀ᵐ x ∂(ν : Measure (ℕ → ℝ)), ∀ k,
      gaussianTerminalOriginal S U D A R C hD (X x) k =
        x (ternaryMixedRoleLabel (RoleProjectedLabel.base S U D A V W R k) j) := by
  filter_upwards [hX,originalWindow_recovers_ae S U D A R hU hD ν hν] with x hx hrec
  intro k
  let n := max (D k) (Encodable.encode k + 1)
  change (∑ a, R.coeff n k a * (X x).val n ⟨⟨D k,hD k⟩,a⟩) = _
  change (X x).val = _ at hx
  rw [hx]
  exact (hrec n k j (Nat.le_max_left _ _) ((Nat.lt_succ_self _).trans_le (Nat.le_max_right _ _))).symm

theorem gaussianTerminalTail_actual (C : GaussianHeadCoefficients S U D A V W R) (hD : ∀ k, 0 < D k) (hU : (U : Filter ℕ) ≤ atTop)
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : RoleProjectedMarginals S U D A V W R ν)
    (j : Fin 3) (X : (ℕ → ℝ) → GaussianCompatibleHeadPath S U D A V W R C)
    (hX : (Subtype.val ∘ X) =ᵐ[(ν : Measure (ℕ → ℝ))] gaussianHeadPath S U D A V W R j) :
    ∀ᵐ x ∂(ν : Measure (ℕ → ℝ)), ∀ n k,
      gaussianTerminalTail S U D A R C hD n (X x) k =
        x (ternaryMixedRoleLabel (RoleProjectedLabel.pend S U D A V W R n k) j) := by
  filter_upwards [hX,gaussianTerminalOriginal_actual S U D A R C hD hU ν hν j X hX,
    RoleProjectedCatalogue_split_ae S U hU D A V W R hD ν hν] with x hx hbase hsplit
  intro n k
  unfold gaussianTerminalTail
  change (X x).val = _ at hx
  rw [hbase k,hx,hsplit n k j]
  simp only [gaussianHeadPath]
  abel

/-- The actual head path construction keeps the entire joint head independent
of any role's recovered tail, as required for conditional hitting. -/
theorem gaussianTerminal_jointHead_independent (C : GaussianHeadCoefficients S U D A V W R) (hD : ∀ k, 0 < D k) (hU : (U : Filter ℕ) ≤ atTop)
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : RoleProjectedMarginals S U D A V W R ν)
    (X : Fin 3 → (ℕ → ℝ) → GaussianCompatibleHeadPath S U D A V W R C)
    (hX : ∀ j, (Subtype.val ∘ X j) =ᵐ[(ν : Measure (ℕ → ℝ))] gaussianHeadPath S U D A V W R j)
    (n : ℕ) (j : Fin 3) :
    IndepFun (fun (x : ℕ → ℝ) (l : Fin 3) => (X l x).val n)
      (gaussianTerminalTail S U D A R C hD n ∘ X j) (ν : Measure (ℕ → ℝ)) := by
  let Q : (RoleProjectedHead S U D A V W R n × Fin 3 → ℝ) →
      (Fin 3 → RoleProjectedHead S U D A V W R n → ℝ) := fun z l a => z (a,l)
  let T : (K × Fin 3 → ℝ) → (K → ℝ) := fun z a => z (a,j)
  have hQ : Measurable Q := Measurable.of_eval fun l => Measurable.of_eval fun a => measurable_pi_apply _
  have hT : Measurable T := Measurable.of_eval fun a => measurable_pi_apply _
  have hi := (RoleProjectedCatalogue_independent S U hU D A V W R ν hν n).comp hQ hT
  have hX' : ∀ᵐ x ∂(ν : Measure (ℕ → ℝ)), ∀ l,
      (Subtype.val ∘ X l) x = gaussianHeadPath S U D A V W R l x := by
    simp only [ae_all_iff]
    exact hX
  apply hi.congr
  · filter_upwards [hX'] with x hx
    funext l a
    have he := congrFun (congrFun (hx l) n) a
    exact he.symm
  · filter_upwards [gaussianTerminalTail_actual S U D A R C hD hU ν hν j (X j) (hX j)] with x hx
    funext a
    exact (hx n a).symm

/-- Observed original coordinates, recovered from any compatible window
and its primitive tail. No assertion about reconstructing later windows is needed. -/
@[expose] noncomputable def gaussianObserveSplit (hD : ∀ k, 0 < D k) (n : ℕ)
    (z : (RoleProjectedHead S U D A V W R n → ℝ) × (K → ℝ)) (k : K) : ℝ :=
  (∑ j, R.coeff n k j * z.1 ⟨⟨D k,hD k⟩,j⟩) + z.2 k

theorem measurable_gaussianObserveSplit (hD : ∀ k, 0 < D k) (n : ℕ) :
    Measurable (gaussianObserveSplit S U D A R hD n) := by
  refine Measurable.of_eval fun k => Measurable.add ?_ ((measurable_pi_apply k).comp measurable_snd)
  exact Finset.measurable_sum _ fun a _ => measurable_const.mul
    ((measurable_pi_apply (⟨⟨D k,hD k⟩,a⟩ : RoleProjectedHead S U D A V W R n)).comp measurable_fst)

theorem gaussianObserveSplit_recovers (C : GaussianHeadCoefficients S U D A V W R)
    (hD : ∀ k, 0 < D k) (n : ℕ) (z : GaussianCompatibleHeadPath S U D A V W R C) :
    gaussianObserveSplit S U D A R hD n (z.val n,gaussianTerminalTail S U D A R C hD n z) =
      gaussianTerminalOriginal S U D A R C hD z := by
  funext k
  unfold gaussianObserveSplit gaussianTerminalTail
  simp only [Prod.fst, Prod.snd]
  linarith

#print axioms gaussianObserveSplit_recovers
#print axioms gaussianTerminal_jointHead_independent
#print axioms gaussianTerminalOriginal_actual
#print axioms gaussianTerminalTail_actual
#print axioms exists_gaussianTerminal
end Green17.PhaseHaar
