module
public import Green17.ResidualLaterLaw
public import Green17.AveragedGaussianPrefix
public import Green17.GlobalSharedGaussianCoherence

public section
open MeasureTheory Filter WithLp
open scoped Topology BigOperators
namespace Green17.PhaseHaar
open Green17.PrefixHitting Green17.SymmetricChaos

@[expose] def coherentCoeffCode {m : ℕ} (r : ℕ) (h : Fin m → Fin 3) (j : Fin 3) : ℕ :=
  Encodable.encode (α := GlobalJointTest) (.inl (m,physicalPrefixCoeffIndex r h,j))

@[expose] noncomputable def allGaussianResidualFeature
    (c : ∀ m, RawCoefficientFamily m (ℕ → ℝ)) (x : RoleRawSpace (ℕ → ℝ) true) : ℝ :=
  c 0 (fun _ => 0) (x.1,rawTail 0 x.2)

theorem rawRoleObservation_fromOld (x : ℕ → ℝ) (p : (ℕ × Fin 2) × Fin 3) :
    coordinateRelabel complementResidualRename x (globalPhysicalRawNum p) =
      if p.1.2 = 0 then (residualRolePairRead p.2 x p.1.1).1 else (residualRolePairRead p.2 x p.1.1).2 := by
  rcases p with ⟨⟨r,k⟩,j⟩
  unfold coordinateRelabel globalPhysicalRawNum
  rw [complementResidualRename_role]
  fin_cases k <;> rfl

variable (ξ ν : ProbabilityMeasure (ℕ → ℝ))
variable (γ : Measure (ℕ → ℝ)) [IsProbabilityMeasure γ]
variable (hR : MeasurePreserving (coordinateRelabel complementResidualRename)
  (ξ : Measure (ℕ → ℝ)) (ν : Measure (ℕ → ℝ)))
variable (hLaw : ∀ j, MeasurePreserving (residualRoleProductRead j)
  (ξ : Measure (ℕ → ℝ)) (roleRawProd γ true))
variable (Z : ℕ → ((ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ))

include hR hLaw in
set_option maxHeartbeats 1000000 in
/-- The old coherent identities yield one exact feature expansion on the
actual Gaussian raw/residual product. -/
theorem residualFeature_coherent
    (r : ℕ) (c : ∀ m, RawCoefficientFamily m (ℕ → ℝ))
    (hC : ∀ m h, Measurable (c m h))
    (hCoeff : ∀ m h j,
      ((Z (coherentCoeffCode r h j)) : (ℕ → ℝ) → ℝ) ∘ coordinateRelabel complementResidualRename
        =ᵐ[(ξ : Measure (ℕ → ℝ))] c m h ∘ residualLaterPairRead m j)
    (hRaw : ∀ q p, globalJointTestDecode q = .inr p →
      (Z q : (ℕ → ℝ) → ℝ) =ᵐ[(ν : Measure (ℕ → ℝ))] fun x => x (globalPhysicalRawNum p))
    (hCo : ∀ m j, (fun x => prefixCoherenceRelation m
      (lpVectorRead (ν : Measure (ℕ → ℝ)) (fun a => Z (prefixCoherenceCode m r j a)) x))
        =ᵐ[(ν : Measure (ℕ → ℝ))] 0) :
    (∀ m h, MemLp (c m h) 2 (γ.prod (rawLaterLaw gaussianPairMeasure m))) ∧
    Measurable (allGaussianResidualFeature c) ∧ MemLp (allGaussianResidualFeature c) 2 (roleRawProd γ true) ∧
    ∀ m, allGaussianResidualFeature c =ᵐ[roleRawProd γ true]
      hybridRawPolynomial true m (c m) ∘ hybridRawRead m := by
  have hcL (m) (h : Fin m → Fin 3) := residualCoefficient_memLp_of_read
    (ξ : Measure (ℕ → ℝ)) (ν : Measure (ℕ → ℝ)) complementResidualRename hR
    (Z (coherentCoeffCode r h 0)) γ m 0 (hLaw 0) (c m h) (hC m h) (hCoeff m h 0)
  let f := allGaussianResidualFeature c
  have hf : Measurable f := (hC 0 (fun _ => 0)).comp
    (measurable_id.prodMap (measurable_rawTail 0))
  have hLp : MemLp f 2 (roleRawProd γ true) :=
    (hcL 0 (fun _ => 0)).comp_measurePreserving (residueLaterProjection_preserving γ 0)
  refine ⟨hcL,hf,hLp,fun m => ?_⟩
  let t := hybridRawPolynomial true m (c m) ∘ hybridRawRead m
  have ht : Measurable t := by
    let B := (Fin m → RoleHybridSite true) × ((ℕ → ℝ) × GaussianRawTail m)
    have Hb : Measurable (hybridRawPolynomial true m (c m) : B → ℝ) := by
      unfold hybridRawPolynomial physicalHeadScore
      exact Finset.measurable_sum _ (fun k _ => (Finset.measurable_prod _ fun i _ =>
        (measurable_roleHybridSiteMode true (k i)).comp ((measurable_pi_apply i).comp measurable_fst)).mul
        ((hC m k).comp measurable_snd))
    exact Hb.comp (hybridRawRead_preserving γ m).measurable
  have hFP := hCoeff 0 (fun _ => 0) 0
  have hCP := ae_all_iff.2 (fun h => hCoeff m h 0)
  have hRP : ∀ᵐ x ∂(ξ : Measure (ℕ → ℝ)), ∀ (b : Fin m) (k : Fin 2),
      Z (prefixCoherenceCode m r 0 (.inr (.inr (b,k)))) (coordinateRelabel complementResidualRename x) =
        if k = 0 then (residualRolePairRead 0 x b.val).1 else (residualRolePairRead 0 x b.val).2 := by
    apply ae_all_iff.2
    intro b
    apply ae_all_iff.2
    intro k
    have H := hR.quasiMeasurePreserving.ae_eq_comp
      (hRaw (prefixCoherenceCode m r 0 (.inr (.inr (b,k)))) ((b.val,k),0) (globalJointTestDecode_encode _))
    filter_upwards [H] with x hx
    exact hx.trans (rawRoleObservation_fromOld x _)
  have hWeak := hR.quasiMeasurePreserving.ae_eq_comp (hCo m 0)
  have hAe : (f ∘ residualRoleProductRead 0) =ᵐ[(ξ : Measure (ℕ → ℝ))] t ∘ residualRoleProductRead 0 := by
    filter_upwards [hFP,hCP,hRP,hWeak] with x hFx hCx hRx hx
    change prefixCoherenceRelation m
      (lpVectorRead (ν : Measure (ℕ → ℝ)) (fun a => Z (prefixCoherenceCode m r 0 a))
        (coordinateRelabel complementResidualRename x)) = 0 at hx
    unfold prefixCoherenceRelation lpVectorRead at hx
    have he := sub_eq_zero.mp hx
    change f (residualRoleProductRead 0 x) = t (residualRoleProductRead 0 x)
    change (Z (coherentCoeffCode r (fun _ : Fin 0 => 0) 0) (coordinateRelabel complementResidualRename x)) =
      (∑ h : Fin m → Fin 3, (∏ b, if h b = 0 then 1 else
        Z (prefixCoherenceCode m r 0 (.inr (.inr (b,siteModeComponent (h b)))))
          (coordinateRelabel complementResidualRename x)) *
        Z (coherentCoeffCode r h 0) (coordinateRelabel complementResidualRename x)) at he
    have hF' : Z (coherentCoeffCode r (fun _ : Fin 0 => 0) 0)
        (coordinateRelabel complementResidualRename x) = f (residualRoleProductRead 0 x) := hFx
    rw [hF'] at he
    rw [he]
    unfold t hybridRawPolynomial physicalHeadScore
    simp only [Function.comp_apply]
    apply Finset.sum_congr rfl
    intro h _
    have h' : Z (coherentCoeffCode r h 0) (coordinateRelabel complementResidualRename x) =
        c m h (residualLaterPairRead m 0 x) := hCx h
    rw [h']
    congr 1
    apply Finset.prod_congr rfl
    intro b _
    rw [hRx b (siteModeComponent (h b))]
    change (if h b = 0 then 1 else if siteModeComponent (h b) = 0 then
      (residualRolePairRead 0 x b.val).1 else (residualRolePairRead 0 x b.val).2) =
      gaussianPairMode (h b) (residualRolePairRead 0 x b.val)
    generalize h b = k
    fin_cases k <;> simp [gaussianPairMode,siteModeComponent]
  have H := (ae_map_iff (hLaw 0).aemeasurable (measurableSet_eq_fun hf ht)).2 hAe
  rwa [(hLaw 0).map_eq] at H

#print axioms residualFeature_coherent
end Green17.PhaseHaar
