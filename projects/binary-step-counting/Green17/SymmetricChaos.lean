module
public import Green17.HermiteProduct
public import Mathlib.GroupTheory.Perm.DomMulAct
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Tactic.Linarith

public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Green17.SymmetricChaos
open HermiteProduct
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}

@[expose] def multiplicity (u : Fin d → ι) (i : ι) : ℕ := Fintype.card {s // u s = i}

abbrev Multi (ι : Type*) [Fintype ι] [DecidableEq ι] (d : ℕ) :=
  ↥(Finset.univ.image (multiplicity (ι := ι) (d := d)))

@[expose] def profile (u : Fin d → ι) : Multi ι d :=
  ⟨multiplicity u, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

@[expose] def copies (α : Multi ι d) : ℕ := Fintype.card {u // profile u = α}

theorem copies_pos (α : Multi ι d) : 0 < copies α := by
  obtain ⟨u, _, hu⟩ := Finset.mem_image.mp α.property
  exact Fintype.card_pos_iff.mpr ⟨⟨u, Subtype.ext hu⟩⟩

noncomputable def representative (α : Multi ι d) : {u // profile u = α} :=
  Classical.choice (Fintype.card_pos_iff.mp (copies_pos α))

@[expose] def Symmetric (A : (Fin d → ι) → ℝ) : Prop :=
  ∀ (u : Fin d → ι) (σ : Equiv.Perm (Fin d)), A (u ∘ σ) = A u

omit [Fintype ι] in
theorem multiplicity_comp (u : Fin d → ι) (σ : Equiv.Perm (Fin d)) :
    multiplicity (u ∘ σ) = multiplicity u := by
  funext i
  exact Fintype.card_congr (σ.subtypeEquiv (fun _ => Iff.rfl))

omit [Fintype ι] in
theorem exists_perm_of_multiplicity {u v : Fin d → ι} (h : multiplicity u = multiplicity v) :
    ∃ σ : Equiv.Perm (Fin d), u ∘ σ = v := by
  classical
  let e (i : ι) : {s // v s = i} ≃ {s // u s = i} :=
    Fintype.equivOfCardEq (congrFun h.symm i)
  let σ : Equiv.Perm (Fin d) :=
    (Equiv.sigmaFiberEquiv v).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv u))
  refine ⟨σ, ?_⟩
  funext s
  exact (e (v s) ⟨s, rfl⟩).property

theorem symmetric_eq_of_profile_eq {A : (Fin d → ι) → ℝ} (hA : Symmetric A)
    {u v : Fin d → ι} (h : profile u = profile v) : A u = A v := by
  have he : multiplicity u = multiplicity v := congrArg Subtype.val h
  obtain ⟨σ, hσ⟩ := exists_perm_of_multiplicity he
  rw [← hσ]
  exact (hA u σ).symm

@[expose] noncomputable def chaos (A : (Fin d → ι) → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ u, A u * raw (multiplicity u) x

@[expose] noncomputable def amplitude (A : (Fin d → ι) → ℝ) (α : Multi ι d) : ℝ :=
  ∑ u : {u // profile u = α}, A u.val

theorem sum_profile {M : Type*} [AddCommMonoid M] (f : (Fin d → ι) → M) :
    (∑ u, f u) = ∑ α : Multi ι d, ∑ u : {u // profile u = α}, f u.val := by
  let e := Equiv.sigmaFiberEquiv (profile (ι := ι) (d := d))
  trans ∑ z : Σ α : Multi ι d, {u // profile u = α}, f z.2.val
  · exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  · exact Fintype.sum_sigma _

theorem chaos_grouped (A : (Fin d → ι) → ℝ) (x : ι → ℝ) :
    chaos A x = ∑ α : Multi ι d, amplitude A α * raw α.val x := by
  unfold chaos amplitude
  rw [sum_profile]
  apply Finset.sum_congr rfl
  intro α _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  have hu : multiplicity u.val = α.val := congrArg Subtype.val u.property
  rw [hu]

theorem amplitude_eq_copies_mul {A : (Fin d → ι) → ℝ} (hA : Symmetric A)
    (α : Multi ι d) : amplitude A α = (copies α : ℝ) * A (representative α).val := by
  unfold amplitude
  calc
    _ = ∑ _ : {u // profile u = α}, A (representative α).val := by
      apply Finset.sum_congr rfl
      intro u _
      exact symmetric_eq_of_profile_eq hA (u.property.trans (representative α).property.symm)
    _ = _ := by simp [copies,nsmul_eq_mul]

theorem orbit_iff_profile (u v : Fin d → ι) :
    v ∈ MulAction.orbit (Equiv.Perm (Fin d))ᵈᵐᵃ u ↔ profile v = profile u := by
  change (∃ g : (Equiv.Perm (Fin d))ᵈᵐᵃ, g • u = v) ↔ _
  constructor
  · rintro ⟨g, rfl⟩
    apply Subtype.ext
    exact multiplicity_comp u (DomMulAct.mk.symm g)
  · intro h
    have he : multiplicity u = multiplicity v := congrArg Subtype.val h.symm
    obtain ⟨g, hg⟩ := exists_perm_of_multiplicity he
    exact ⟨DomMulAct.mk g, hg⟩

theorem copies_factorial_nat (α : Multi ι d) :
    copies α * (∏ i, (α.val i).factorial) = d.factorial := by
  classical
  let u := (representative α).val
  have hu : profile u = α := (representative α).property
  have hm : multiplicity u = α.val := congrArg Subtype.val hu
  let G := (Equiv.Perm (Fin d))ᵈᵐᵃ
  let eG : G ≃ Equiv.Perm (Fin d) := DomMulAct.mk.symm
  let : Fintype G := Fintype.ofEquiv _ eG.symm
  let eO : MulAction.orbit G u ≃ {v // profile v = α} :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun v => by simpa only [Equiv.refl_apply, hu] using orbit_iff_profile u v)
  let eS : MulAction.stabilizer G u ≃ {g : Equiv.Perm (Fin d) // u ∘ g = u} :=
    Equiv.subtypeEquiv DomMulAct.mk.symm (fun _ => DomMulAct.mem_stabilizer_iff)
  let : Fintype (MulAction.stabilizer G u) := Fintype.ofEquiv _ eS.symm
  have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (G := G) u
  rw [Fintype.card_congr eO, Fintype.card_congr eS, DomMulAct.stabilizer_card,
    Fintype.card_congr eG, Fintype.card_perm,
    Fintype.card_fin] at h
  change copies α * (∏ i, (multiplicity u i).factorial) = d.factorial at h
  rwa [hm] at h
theorem copies_factorial (α : Multi ι d) :
    (copies α : ℝ) * factorialWeight α.val = (d.factorial : ℝ) := by
  unfold factorialWeight
  rw [← Nat.cast_prod, ← Nat.cast_mul, copies_factorial_nat]

@[expose] noncomputable def coefficient (A : (Fin d → ι) → ℝ) (α : Multi ι d) : ℝ :=
  amplitude A α * Real.sqrt (factorialWeight α.val)

theorem chaos_normalized (A : (Fin d → ι) → ℝ) (x : ι → ℝ) :
    chaos A x = ∑ α : Multi ι d, coefficient A α * ψ α.val x := by
  rw [chaos_grouped]
  apply Finset.sum_congr rfl
  intro α _
  have h := Real.sqrt_ne_zero'.mpr (factorialWeight_pos α.val)
  simp only [coefficient, ψ, mul_assoc]
  rw [mul_inv_cancel_left₀ h]

theorem coefficient_div_sqrt_factorial {A : (Fin d → ι) → ℝ} (hA : Symmetric A) (α : Multi ι d) :
    coefficient A α / Real.sqrt (d.factorial : ℝ) =
      Real.sqrt (copies α : ℝ) * A (representative α).val := by
  have hc : 0 < (copies α : ℝ) := by exact_mod_cast copies_pos α
  have hw := factorialWeight_pos α.val
  rw [← copies_factorial α, Real.sqrt_mul hc.le, coefficient, amplitude_eq_copies_mul hA]
  have hcs := Real.sqrt_ne_zero'.mpr hc
  have hws := Real.sqrt_ne_zero'.mpr hw
  field_simp
  rw [Real.sq_sqrt hc.le, mul_comm]

theorem integrable_chaos_mul (A B : (Fin d → ι) → ℝ) :
    Integrable (fun x => chaos A x * chaos B x) (std ι) := by
  simp_rw [chaos_normalized, Finset.sum_mul, Finset.mul_sum]
  refine integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ => ?_
  have h := (integrable_ψ_mul α.val β.val).const_mul (coefficient A α * coefficient B β)
  convert h using 1
  funext x
  ring

theorem integral_chaos_mul_coefficients (A B : (Fin d → ι) → ℝ) :
    (∫ x, chaos A x * chaos B x ∂std ι) =
      ∑ α : Multi ι d, coefficient A α * coefficient B α := by
  classical
  have hp (α β : Multi ι d) :
    Integrable (fun x => coefficient A α * ψ α.val x * (coefficient B β * ψ β.val x))
      (std ι) := by
    have h := (integrable_ψ_mul α.val β.val).const_mul (coefficient A α * coefficient B β)
    convert h using 1
    funext x
    ring
  simp_rw [chaos_normalized, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ (fun α _ => integrable_finsetSum _ fun β _ => hp α β)]
  refine Finset.sum_congr rfl (fun α _ => ?_)
  rw [integral_finsetSum _ (fun β _ => hp α β), Finset.sum_eq_single α]
  · have he : ∀ x, coefficient A α * ψ α.val x * (coefficient B α * ψ α.val x) =
        (coefficient A α * coefficient B α) * (ψ α.val x * ψ α.val x) := by intro x; ring
    simp_rw [he, integral_const_mul, integral_ψ_mul]
    simp
  · intro β _ hne
    have hne' : α.val ≠ β.val := fun h => hne (Subtype.ext h.symm)
    have he : ∀ x, coefficient A α * ψ α.val x * (coefficient B β * ψ β.val x) =
        (coefficient A α * coefficient B β) * (ψ α.val x * ψ β.val x) := by intro x; ring
    simp_rw [he, integral_const_mul, integral_ψ_mul]
    simp [hne']
  · simp

theorem integral_chaos_mul_symmetric {A B : (Fin d → ι) → ℝ}
    (hA : Symmetric A) (hB : Symmetric B) :
    (∫ x, chaos A x * chaos B x ∂std ι) = (d.factorial : ℝ) * ∑ u, A u * B u := by
  rw [integral_chaos_mul_coefficients, sum_profile (fun u => A u * B u), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun α _ => ?_)
  simp only [coefficient, amplitude_eq_copies_mul hA, amplitude_eq_copies_mul hB]
  have hw := factorialWeight_pos α.val
  have he : (∑ u : {u // profile u = α}, A u.val * B u.val) =
      (copies α : ℝ) * (A (representative α).val * B (representative α).val) := by
    calc
      _ = ∑ _ : {u // profile u = α}, A (representative α).val * B (representative α).val := by
        refine Finset.sum_congr rfl (fun u _ => ?_)
        have h := u.property.trans (representative α).property.symm
        rw [symmetric_eq_of_profile_eq hA h, symmetric_eq_of_profile_eq hB h]
      _ = _ := by simp [copies,nsmul_eq_mul]
  rw [he, ← copies_factorial α]
  calc
    _ = (copies α : ℝ)^2 * (Real.sqrt (factorialWeight α.val))^2 *
        (A (representative α).val * B (representative α).val) := by ring
    _ = _ := by rw [Real.sq_sqrt hw.le]; ring

theorem multiplicity_total (u : Fin d → ι) : ∑ i, multiplicity u i = d := by
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv u)
  simpa only [Fintype.card_sigma, Fintype.card_fin, multiplicity] using h

theorem profile_total (α : Multi ι d) : ∑ i, α.val i = d := by
  have h : multiplicity (representative α).val = α.val :=
    congrArg Subtype.val (representative α).property
  rw [← h, multiplicity_total]

theorem integral_chaos_mul_different_degrees {e : ℕ} (hne : d ≠ e)
    (A : (Fin d → ι) → ℝ) (B : (Fin e → ι) → ℝ) :
    (∫ x, chaos A x * chaos B x ∂std ι) = 0 := by
  classical
  have hp (α : Multi ι d) (β : Multi ι e) :
    Integrable (fun x => coefficient A α * ψ α.val x * (coefficient B β * ψ β.val x))
      (std ι) := by
    have h := (integrable_ψ_mul α.val β.val).const_mul (coefficient A α * coefficient B β)
    convert h using 1
    funext x
    ring
  simp_rw [chaos_normalized, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ (fun α _ => integrable_finsetSum _ fun β _ => hp α β)]
  refine Finset.sum_eq_zero (fun α _ => ?_)
  rw [integral_finsetSum _ (fun β _ => hp α β)]
  refine Finset.sum_eq_zero (fun β _ => ?_)
  have hne' : α.val ≠ β.val := by
    intro h
    apply hne
    rw [← profile_total α, ← profile_total β, h]
  have he : ∀ x, coefficient A α * ψ α.val x * (coefficient B β * ψ β.val x) =
      (coefficient A α * coefficient B β) * (ψ α.val x * ψ β.val x) := by intro x; ring
  simp_rw [he, integral_const_mul, integral_ψ_mul]
  simp [hne']

#print axioms integral_chaos_mul_different_degrees
#print axioms copies_factorial_nat
#print axioms coefficient_div_sqrt_factorial
#print axioms integral_chaos_mul_symmetric
end Green17.SymmetricChaos
