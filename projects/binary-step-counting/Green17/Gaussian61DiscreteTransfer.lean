module
public import Green17.Gaussian61ActualLaw
public import Green17.TernarySupportUniformCounting

public section
open Filter MeasureTheory Set WithLp
open scoped Topology BigOperators ENNReal
namespace Green17.GaussianCounting
open Green17 PhaseHaar

set_option backward.isDefEq.respectTransparency false

@[expose] def gaussian61Width (n m : ℕ) := m * (n*2)

@[expose] noncomputable def gaussian61Arrangement (n m : ℕ) :
    (Fin m × Gaussian61Block n) ≃ Fin (gaussian61Width n m) :=
  (Fintype.equivFin _).trans (finCongr (by simp [gaussian61Width,Fintype.card_prod]))

@[expose] noncomputable def gaussian61Curry (n m : ℕ) :
    (Fin (gaussian61Width n m) → ternaryPhaseSupport) ≃ (Fin m → Gaussian61Sample n) where
  toFun x i k := x (gaussian61Arrangement n m (i,k))
  invFun x k := x ((gaussian61Arrangement n m).symm k).1 ((gaussian61Arrangement n m).symm k).2
  left_inv x := by funext i; simp
  right_inv x := by funext i k; simp

theorem gaussian61Curry_map (n m : ℕ) :
    (finiteProgressionMeasure (gaussian61Width n m)).map (gaussian61Curry n m) =
      Measure.pi (fun _ : Fin m => gaussian61SampleLaw n) := by
  classical
  let q := gaussian61Curry n m
  have hm : Measurable q := measurable_of_finite _
  apply MeasureTheory.ext_iff_measureReal_singleton.mpr
  intro x
  have he : q ⁻¹' {x} = {q.symm x} := by
    ext y
    simp only [mem_preimage,mem_singleton_iff]
    exact q.apply_eq_iff_eq_symm_apply
  change ((finiteProgressionMeasure _).map q).real {x} = _
  rw [map_measureReal_apply hm (measurableSet_singleton _),he,Measure.real,Measure.real]
  congr 1
  unfold finiteProgressionMeasure gaussian61SampleLaw
  rw [Measure.pi_singleton,Measure.pi_singleton]
  simp only [Measure.pi_singleton]
  let μ : Measure ternaryPhaseSupport := ternaryPhaseProbability
  let G (a : Fin m × Gaussian61Block n) := μ {x a.1 a.2}
  calc
    _ = ∏ a : Fin m × Gaussian61Block n, G a :=
      Fintype.prod_equiv (gaussian61Arrangement n m).symm
        (G ∘ (gaussian61Arrangement n m).symm) G (fun _ => rfl)
    _ = _ := Fintype.prod_prod_type G

@[expose] noncomputable def gaussian61WordRead (n m : ℕ)
    (w : F3 (gaussian61Width n m)) (k : Gaussian61Block n) : ℂ :=
  (↑((Real.sqrt (m : ℝ))⁻¹) : ℂ) *
    ∑ i : Fin m, orientedScore k.2 (w (gaussian61Arrangement n m (i,k)))

theorem gaussian61DiscreteLaw_map (n m : ℕ) :
    (gaussian61DiscreteLaw n m : Measure (Fin 3 → Gaussian61Row n)) =
      (finiteProgressionMeasure (gaussian61Width n m)).map
        (fun x j => gaussian61WordRead n m (finiteProgressionRole j x)) := by
  let G := finiteIIDSum (scoreVector (n := n)) m
  have hG : Measurable G := measurable_of_finite _
  have hR := (continuous_complexRoleRead n).measurable
  have hC : Measurable (gaussian61Curry n m) := measurable_of_finite _
  change ((Measure.pi (fun _ : Fin m => gaussian61SampleLaw n)).map G).map complexRoleRead = _
  rw [← gaussian61Curry_map n m,Measure.map_map hR hG,Measure.map_map (hR.comp hG) hC]
  congr 1
  funext x j k
  exact complexRoleRead_finiteIIDSum (gaussian61Curry n m x) j k

theorem gaussian61DiscreteLaw_role (n m : ℕ) (j : Fin 3) :
    ((gaussian61DiscreteLaw n m).map (fun x => x j) : Measure (Gaussian61Row n)) =
      (Measure.pi (fun _ : Fin (gaussian61Width n m) => ternaryRoleMeasure)).map (gaussian61WordRead n m) := by
  change (gaussian61DiscreteLaw n m : Measure (Fin 3 → Gaussian61Row n)).map
    (fun x : Fin 3 → Gaussian61Row n => x j) = _
  rw [gaussian61DiscreteLaw_map,Measure.map_map (measurable_pi_apply j) (measurable_of_finite _)]
  change (finiteProgressionMeasure _).map
    (gaussian61WordRead n m ∘ finiteProgressionRole j) = _
  rw [← Measure.map_map (measurable_of_finite _) (measurable_of_finite _),finiteProgressionRole_map]

@[expose] noncomputable def gaussian61MarginalLaw (n : ℕ) : ProbabilityMeasure (Gaussian61Row n) :=
  (gaussian61JointLaw n).map (fun x => x 0)

theorem gaussian61JointLaw_role (n : ℕ) (j : Fin 3) :
    (gaussian61JointLaw n).map (fun x => x j) = gaussian61MarginalLaw n := by
  have H (a : Fin 3) := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (gaussian61DiscreteLaw_tendsto n) (continuous_apply a)
  apply tendsto_nhds_unique (H j)
  apply (H 0).congr'
  apply Filter.Eventually.of_forall
  intro m
  apply Subtype.ext
  exact (gaussian61DiscreteLaw_role n m 0).trans (gaussian61DiscreteLaw_role n m j).symm

theorem gaussian61DiscreteLaw_uniform (α : ℝ) (hα : 0 < α) :
    ∃ β : ℝ, 0 < β ∧ ∀ n, 0 < n → ∀ C : Set (Gaussian61Row n), MeasurableSet C →
      ∀ᶠ m in atTop, ENNReal.ofReal α ≤
        ((gaussian61DiscreteLaw n m).map (fun x => x 0) : Measure (Gaussian61Row n)) C →
          ENNReal.ofReal β ≤ (gaussian61DiscreteLaw n m : Measure (Fin 3 → Gaussian61Row n)) (tripleEvent C) := by
  classical
  obtain ⟨β,hβ,hCount⟩ := finiteProgressionMeasure_uniform α hα
  refine ⟨β,hβ,?_⟩
  intro n hn C hC
  have hGrow : Tendsto (gaussian61Width n) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop k] with m hm
    exact hm.trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < n*2))
  filter_upwards [hGrow.eventually hCount] with m hm hDense
  let A : Finset (F3 (gaussian61Width n m)) := Finset.univ.filter (fun w => gaussian61WordRead n m w ∈ C)
  have hA : (A : Set (F3 (gaussian61Width n m))) = gaussian61WordRead n m ⁻¹' C := by
    ext x; simp [A]
  rw [gaussian61DiscreteLaw_role, ← finiteProgressionRole_map (j := 0)]
    at hDense
  have hW : Measurable (gaussian61WordRead n m) := measurable_of_finite _
  have hRole : Measurable (finiteProgressionRole (n := gaussian61Width n m) 0) := measurable_of_finite _
  rw [Measure.map_map hW hRole,Measure.map_apply (hW.comp hRole) hC] at hDense
  have hD' : α ≤ (finiteProgressionMeasure (gaussian61Width n m)).real ((finiteProgressionRole 0) ⁻¹' (A : Set _)) := by
    rw [hA]
    have hd := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (measure_ne_top
      (finiteProgressionMeasure (gaussian61Width n m)) ((gaussian61WordRead n m ∘ finiteProgressionRole 0) ⁻¹' C))).mpr hDense
    rw [ENNReal.toReal_ofReal hα.le] at hd
    exact hd
  have hT : MeasurableSet (tripleEvent C) := by
    rw [show tripleEvent C = ⋂ j : Fin 3, (fun x : Fin 3 → Gaussian61Row n => x j) ⁻¹' C from Set.ofPred_forall _]
    exact MeasurableSet.iInter fun j => measurable_pi_apply j hC
  rw [gaussian61DiscreteLaw_map,Measure.map_apply (measurable_of_finite _) hT]
  have hExact : (fun x j => gaussian61WordRead n m (finiteProgressionRole j x)) ⁻¹' tripleEvent C =
      {x | ∀ j, finiteProgressionRole j x ∈ A} := by
    ext x
    simp [tripleEvent,A]
  rw [hExact]
  exact (ENNReal.ofReal_le_ofReal (hm A hD')).trans_eq (ENNReal.ofReal_toReal (measure_ne_top _ _))

#print axioms gaussian61DiscreteLaw_uniform
end Green17.GaussianCounting
