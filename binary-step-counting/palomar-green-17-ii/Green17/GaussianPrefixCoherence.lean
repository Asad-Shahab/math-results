module
public import Green17.PhysicalGaussianPrefixRead
public import Green17.CountableVectorRelations
public import Green17.PhysicalPrefixIndex

public section
open Filter MeasureTheory WithLp
open scoped BigOperators Topology
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct

@[expose] def globalJointTestDecode (r : ℕ) : GlobalJointTest :=
  (Encodable.decode (α := GlobalJointTest) r).getD (.inl (0,0,0))

theorem globalJointTestDecode_encode (v : GlobalJointTest) :
    globalJointTestDecode (Encodable.encode v) = v := by
  rw [globalJointTestDecode,Encodable.encodek]
  rfl

abbrev PrefixCoherenceIndex (m : ℕ) := Unit ⊕ ((Fin m → Fin 3) ⊕ (Fin m × Fin 2))

@[expose] def prefixCoherenceRelation (m : ℕ) (z : EuclideanSpace ℝ (PrefixCoherenceIndex m)) : ℝ :=
  z (.inl ()) -
    ∑ h : Fin m → Fin 3,
      (∏ b, if h b = 0 then 1 else z (.inr (.inr (b,siteModeComponent (h b))))) *
      z (.inr (.inl h))

theorem continuous_prefixCoherenceRelation (m : ℕ) : Continuous (prefixCoherenceRelation m) := by
  unfold prefixCoherenceRelation
  refine (show Continuous (fun z : EuclideanSpace ℝ (PrefixCoherenceIndex m) => z (.inl ())) from by fun_prop).sub
    (continuous_finsetSum _ (fun h _ => (continuous_finsetProd _ (fun b _ => ?_)).mul (by fun_prop)))
  by_cases hb : h b = 0
  · simpa only [if_pos hb] using (continuous_const : Continuous (fun _ : EuclideanSpace ℝ (PrefixCoherenceIndex m) => (1:ℝ)))
  · simp only [if_neg hb]
    fun_prop

@[expose] def prefixCoherenceCode (m r : ℕ) (j : Fin 3) : PrefixCoherenceIndex m → ℕ
  | .inl _ => Encodable.encode (α := GlobalJointTest)
      (.inl (0,physicalPrefixCoeffIndex r (fun _ : Fin 0 => 0),j))
  | .inr (.inl h) => Encodable.encode (α := GlobalJointTest)
      (.inl (m,physicalPrefixCoeffIndex r h,j))
  | .inr (.inr (b,k)) => Encodable.encode (α := GlobalJointTest) (.inr ((b.val,k),j))

variable (N : ℕ → ℕ) (hN : ∀ i, 0 < N i)
variable (c : ℕ → ∀ i, (Fin (N i) → Fin 3) → ℝ) (d : ℕ → ℕ)

@[expose] noncomputable def prefixCoherencePhysical (q : ℕ) (i : ℕ) :
    (FullAtomSpace N i → ℝ) →₂[std (FullAtomSpace N i)] ℝ :=
  globalJointPhysicalRole N hN
    (physicalComplementSliceL2 N (fun r => c (Nat.unpair r).1) physicalPrefixCoeffHead
      (fun r => d (Nat.unpair r).1)) (globalJointTestDecode q) i

theorem prefixCoherencePhysical_ae (m r : ℕ) (j : Fin 3) (i : ℕ)
    (hm : m ≤ N i) (hd : ∀ r i w, d r < siteModeDegree w → c r i w = 0) :
    (fun x => prefixCoherenceRelation m
      (lpVectorRead (std (FullAtomSpace N i))
        (fun a => prefixCoherencePhysical N hN c d (prefixCoherenceCode m r j a) i) x))
      =ᵐ[std (FullAtomSpace N i)] 0 := by
  let c' (r : ℕ) := c (Nat.unpair r).1
  let d' (r : ℕ) := d (Nat.unpair r).1
  have h0 := physicalGaussianPrefixPolynomial_ae N hN (Nat.zero_le (N i)) c'
    physicalPrefixCoeffHead d' (fun r i w => hd _ _ _) (physicalPrefixCoeffIndex r (fun _ : Fin 0 => 0))
    (physicalPrefixCoeffIndex r) (fun h => by simp only [c',physicalPrefixCoeffIndex_base])
    (fun h => physicalPrefixCoeffIndex_head r h) j
  have hM := physicalGaussianPrefixPolynomial_ae N hN hm c'
    physicalPrefixCoeffHead d' (fun r i w => hd _ _ _) (physicalPrefixCoeffIndex r (fun _ : Fin 0 => 0))
    (physicalPrefixCoeffIndex r) (fun h => by simp only [c',physicalPrefixCoeffIndex_base])
    (fun h => physicalPrefixCoeffIndex_head r h) j
  filter_upwards [h0,hM] with x h0x hMx
  unfold prefixCoherenceRelation lpVectorRead
  change _ - _ = 0
  rw [sub_eq_zero]
  have hf : (∑ h : Fin 0 → Fin 3, physicalGaussianHeadMode N hN h j x *
        complementPhysicalRole N (physicalComplementSliceL2 N c' physicalPrefixCoeffHead d')
          0 (physicalPrefixCoeffIndex r h) j i x) =
      complementPhysicalRole N (physicalComplementSliceL2 N c' physicalPrefixCoeffHead d')
        0 (physicalPrefixCoeffIndex r (fun _ : Fin 0 => 0)) j i x := by
    rw [Fintype.sum_unique]
    unfold physicalGaussianHeadMode
    rw [show (Finset.univ : Finset (Fin 0)) = ∅ by exact Finset.univ_eq_empty,Finset.prod_empty,one_mul]
    congr 4
    exact Subsingleton.elim _ _
  rw [hf] at h0x
  change prefixCoherencePhysical N hN c d _ i x =
    ∑ h : Fin m → Fin 3,
      (∏ b, if h b = 0 then 1 else prefixCoherencePhysical N hN c d _ i x) *
        prefixCoherencePhysical N hN c d _ i x
  simp only [prefixCoherencePhysical,prefixCoherenceCode,globalJointTestDecode_encode,
    globalJointPhysicalRole]
  exact h0x.symm.trans hMx

#print axioms prefixCoherencePhysical_ae
end Green17.PhaseHaar
