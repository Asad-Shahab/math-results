module
public import Green17.PhaseEmpiricalLimit
public import Green17.MixedMoment

/-! Applying the coordinate deletion estimate to the exact compact phase
characters: mixing against every finitely-many low-degree test. -/
public section
open MeasureTheory Filter Set
open scoped BigOperators Topology
namespace Green17.PhaseHaar

variable {G S : Type*} [AddCommGroup G] [Countable G] {N : ℕ → ℕ}
variable (F : G →+ (S → ScalarPhaseArray N)) (D : Set (Fin 3 → S))
variable [Fintype D] [MeasurableSpace D] [MeasurableSingletonClass D]
variable (μ : Measure D) [IsProbabilityMeasure μ]

omit [Countable G] in
theorem nonresonant_deficit_tendsto (U : Ultrafilter ℕ)
    (K : AddSubgroup (ScalarPhaseArray N))
    (hK : ∀ a ∈ K, a ∈ boundedPhaseSubgroup N U → a = 0)
    (hF : ∀ g s, F g s ∈ K)
    (o : D) (ho : ∀ g j, F g (o.val j) = 0)
    (hμ : ∀ d : D, 0 < μ.real {d}) (a : Fin 3 → G) (ha : a ∉ phaseResonance F D) :
    Tendsto (fun n => ∑ i : Fin (N n),
      (1 - ‖∑ d : D, (μ.real {d} : ℂ) * (AddCircle.toCircle (atomArray F D a d n i) : ℂ)‖))
      (U : Filter ℕ) atTop := by
  classical
  have hsome : ∃ d : D, atomArray F D a d ≠ 0 := by
    by_contra! hh
    apply ha
    exact funext hh
  obtain ⟨d,hd⟩ := hsome
  have hout : atomArray F D a d ∉ boundedPhaseSubgroup N U := fun h =>
    hd (hK _ (K.sum_mem fun j _ => hF (a j) (d.val j)) h)
  have hzero : atomArray F D a o = 0 := by simp [atomArray,ho]
  let c := 8 * μ.real {o} * μ.real {d}
  have hc : 0 < c := mul_pos (mul_pos (by norm_num) (hμ o)) (hμ d)
  apply tendsto_atTop.2
  intro M
  have hh := (tendsto_atTop.1 (energy_tendsto_atTop_of_not_bounded U _ hout)) (M/c)
  filter_upwards [hh] with n hn
  have hl (i : Fin (N n)) :
      c * ‖atomArray F D a d n i‖ ^ 2 ≤
      1 - ‖∑ e : D, (μ.real {e} : ℂ) * (AddCircle.toCircle (atomArray F D a e n i) : ℂ)‖ := by
    have hz : atomArray F D a o n i = 0 := by rw [hzero]; rfl
    have ht := anchored_circle_energy_le_deficit Finset.univ (fun e : D => μ.real {e})
      (fun e => atomArray F D a e n i) (fun _ _ => measureReal_nonneg) (by simp)
      (Finset.mem_univ o) (Finset.mem_univ d) hz
    dsimp [c]
    linarith only [ht]
  calc
    M ≤ c * scalarPhaseEnergy (atomArray F D a d) n := by
      simpa only [mul_comm] using (div_le_iff₀ hc).mp hn
    _ = ∑ i, c * ‖atomArray F D a d n i‖ ^ 2 :=
      Finset.mul_sum _ _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ => hl i

omit [Countable G] in
theorem empirical_nonresonant_mixed_tendsto {J M : Type*} [Fintype J]
    (U : Ultrafilter ℕ) (K : AddSubgroup (ScalarPhaseArray N))
    (hK : ∀ a ∈ K, a ∈ boundedPhaseSubgroup N U → a = 0)
    (hF : ∀ g s, F g s ∈ K)
    (o : D) (ho : ∀ g j, F g (o.val j) = 0)
    (hμ : ∀ d : D, 0 < μ.real {d}) (a : Fin 3 → G) (ha : a ∉ phaseResonance F D)
    (m : ℕ → J → Finset M) (φ : (n : ℕ) → J → M → (Fin (N n) → D) → ℂ)
    (support : (n : ℕ) → J → M → Finset (Fin (N n)))
    (T : (J → ℂ) → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hT : ∀ v, ‖T v‖ ≤ 1)
    (hLip : ∀ x y, ‖T x - T y‖ ≤ C * Real.sqrt (∑ j, ‖x j - y j‖ ^ 2))
    (horth : ∀ n j b, b ∈ m n j → ∀ c, c ∈ m n j → b ≠ c →
      ∑ x : Fin (N n) → D, (coordinateProductWeight (fun _ d => μ.real {d}) x : ℂ) *
        (φ n j b x * star (φ n j c x)) = 0)
    (hmode : ∀ n j b, b ∈ m n j → ∀ x y : Fin (N n) → D,
      (∀ i ∈ support n j b, x i = y i) → φ n j b x = φ n j b y)
    (B : ℝ) (hbudget : ∀ᶠ n in (U : Filter ℕ), (∑ i, mixedCoordinateInfluence
      (fun _ d => μ.real {d}) (m n) (φ n) (support n) i) ≤ B) :
    Tendsto (fun n => tensorMixedMoment (fun _ d => μ.real {d})
      (fun i d => AddCircle.toCircle (atomArray F D a d n i)) (m n) (φ n) T)
      (U : Filter ℕ) (𝓝 0) := by
  let : Nonempty D := ⟨o⟩
  exact tensor_mixed_moment_tendsto_zero _ N (fun _ _ d => μ.real {d})
    (fun n i d => AddCircle.toCircle (atomArray F D a d n i)) m φ support T C hC
    (fun _ _ _ => measureReal_nonneg) (fun _ _ => by simp)
    (fun _ _ _ => by simp) hT hLip horth hmode
    (nonresonant_deficit_tendsto F D μ U K hK hF o ho hμ a ha) B hbudget

omit [Countable G] in
theorem mixedMoment_eq_empirical_integral {J M : Type*} (n : ℕ) (a : Fin 3 → G)
    (m : J → Finset M) (φ : J → M → (Fin (N n) → D) → ℂ)
    (T : (J → ℂ) → ℂ) :
    tensorMixedMoment (fun _ d => μ.real {d})
      (fun i d => AddCircle.toCircle (atomArray F D a d n i)) m φ T =
    ∫ x : Fin (N n) → D, (AddCircle.toCircle ((wordPhase F D n x).val a) : ℂ) *
      T (fun j => ∑ b ∈ m j, φ j b x) ∂(Measure.pi fun _ => μ) := by
  rw [integral_fintype Integrable.of_finite]
  unfold tensorMixedMoment
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have hμx : (Measure.pi fun _ => μ).real {x} = coordinateProductWeight (fun _ d => μ.real {d}) x := by
    rw [Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]
    rfl
  rw [hμx,wordPhase_character]
  simp [coordinateProductPhase,Complex.real_smul,mul_assoc]

#print axioms mixedMoment_eq_empirical_integral

#print axioms empirical_nonresonant_mixed_tendsto
end Green17.PhaseHaar
