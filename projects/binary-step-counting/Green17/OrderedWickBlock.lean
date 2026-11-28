module
public import Green17.ContractionProfile
public import Green17.WickContraction

public section
open scoped BigOperators
namespace Green17.SymmetricChaos
open HermiteProduct WickContraction
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

@[expose] def mkMulti {d : ℕ} (a : ι → ℕ) (h : degree a = d) : Multi ι d :=
  ⟨a, (mem_image_multiplicity_iff a).mpr h⟩

@[expose] def addMulti {p q : ℕ} (a : Multi ι p) (b : Multi ι q) : Multi ι (p+q) :=
  mkMulti (a.val + b.val) (by
    simp only [degree, Pi.add_apply, Finset.sum_add_distrib, profile_total a, profile_total b])

abbrev WordBlock (p q r : ℕ) :=
  Multi ι p × Multi ι q × Multi ι r

abbrev ProfileBlock (p q r : ℕ) :=
  Σ a : Multi ι (p+r), Σ b : Multi ι (q+r), {k : Pattern a.val b.val // order k = r}

omit [DecidableEq ι] in
theorem degree_sub_add {a b : ι → ℕ} (h : ∀ i, b i ≤ a i) :
    degree (a-b) + degree b = degree a := by
  unfold degree
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (h i))

@[expose] def blockForward {p q r : ℕ} : WordBlock (ι := ι) p q r → ProfileBlock (ι := ι) p q r :=
  fun ⟨u,v,c⟩ =>
    ⟨addMulti u c, addMulti v c,
      ⟨fun i => ⟨c.val i, Nat.lt_succ_iff.mpr (le_min (Nat.le_add_left ..) (Nat.le_add_left ..))⟩,
        profile_total c⟩⟩

@[expose] def blockBackward {p q r : ℕ} : ProfileBlock (ι := ι) p q r → WordBlock (ι := ι) p q r :=
  fun ⟨a,b,k⟩ =>
    let c : ι → ℕ := fun i => (k.val i).val
    have hk : degree c = r := k.property
    (mkMulti (a.val-c) (by
      have h := degree_sub_add (a := a.val) (b := c) fun i => (pointwise_bound k.val i).1
      have ha : degree a.val = p+r := profile_total a
      omega),
    mkMulti (b.val-c) (by
      have h := degree_sub_add (a := b.val) (b := c) fun i => (pointwise_bound k.val i).2
      have hb : degree b.val = q+r := profile_total b
      omega),
    mkMulti c hk)

theorem blockLeft {p q r : ℕ} (x : WordBlock (ι := ι) p q r) :
    blockBackward (blockForward x) = x := by
  rcases x with ⟨u,v,c⟩
  apply Prod.ext
  · apply Subtype.ext
    funext i
    exact Nat.add_sub_cancel _ _
  · apply Prod.ext
    · apply Subtype.ext
      funext i
      exact Nat.add_sub_cancel _ _
    · rfl

theorem profileBlock_ext {p q r : ℕ}
    {a a' : Multi ι (p+r)} {b b' : Multi ι (q+r)}
    (ha : a = a') (hb : b = b')
    {k : {k : Pattern a.val b.val // order k = r}}
    {k' : {k : Pattern a'.val b'.val // order k = r}}
    (hk : ∀ i, (k.val i).val = (k'.val i).val) :
    (⟨a,b,k⟩ : ProfileBlock (ι := ι) p q r) = ⟨a',b',k'⟩ := by
  subst a'
  subst b'
  have h : k = k' := Subtype.ext (funext fun i => Fin.ext (hk i))
  subst k'
  rfl

theorem blockRight {p q r : ℕ} (x : ProfileBlock (ι := ι) p q r) :
    blockForward (blockBackward x) = x := by
  rcases x with ⟨a,b,k⟩
  have ha : addMulti (blockBackward (⟨a,b,k⟩ : ProfileBlock (ι := ι) p q r)).1
        (blockBackward (⟨a,b,k⟩ : ProfileBlock (ι := ι) p q r)).2.2 = a := by
    apply Subtype.ext
    funext i
    exact Nat.sub_add_cancel (pointwise_bound k.val i).1
  have hb : addMulti (blockBackward (⟨a,b,k⟩ : ProfileBlock (ι := ι) p q r)).2.1
        (blockBackward (⟨a,b,k⟩ : ProfileBlock (ι := ι) p q r)).2.2 = b := by
    apply Subtype.ext
    funext i
    exact Nat.sub_add_cancel (pointwise_bound k.val i).2
  apply profileBlock_ext ha hb
  intro i
  rfl

@[expose] def blockEquiv {p q r : ℕ} : WordBlock (ι := ι) p q r ≃ ProfileBlock (ι := ι) p q r :=
  ⟨blockForward, blockBackward, blockLeft, blockRight⟩


@[expose] noncomputable def contract {p q r : ℕ}
    (A : (Fin (p+r) → ι) → ℝ) (B : (Fin (q+r) → ι) → ℝ) (z : Fin (p+q) → ι) : ℝ :=
  ∑ w : Fin r → ι,
    A (appendWord (appendWordEquiv.symm z).1 w) * B (appendWord (appendWordEquiv.symm z).2 w)

@[expose] noncomputable def slotFactor (p q r : ℕ) : ℝ :=
  ((p+r).choose r : ℝ) * ((q+r).choose r : ℝ) * (r.factorial : ℝ)

@[expose] noncomputable def wickBlock {p q r : ℕ}
    (A : (Fin (p+r) → ι) → ℝ) (B : (Fin (q+r) → ι) → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ y : ProfileBlock (ι := ι) p q r,
    amplitude A y.1 * amplitude B y.2.1 * (ways y.2.2.val : ℝ) * raw (residual y.2.2.val) x

theorem contraction_chaos_words {p q r : ℕ}
    (A : (Fin (p+r) → ι) → ℝ) (B : (Fin (q+r) → ι) → ℝ) (x : ι → ℝ) :
    chaos (contract A B) x = ∑ u : Fin p → ι, ∑ v : Fin q → ι, ∑ w : Fin r → ι,
      A (appendWord u w) * B (appendWord v w) * raw (multiplicity u + multiplicity v) x := by
  unfold chaos
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (appendWordEquiv (ι := ι) (d := p) (e := q)).symm
  intro z
  obtain ⟨⟨u,v⟩, rfl⟩ := (appendWordEquiv (ι := ι) (d := p) (e := q)).surjective z
  simp only [contract, Equiv.symm_apply_apply, Finset.sum_mul]
  have he : appendWordEquiv (u,v) = appendWord u v := rfl
  rw [he, multiplicity_appendWord]

theorem profile_append {p r : ℕ} (u : Fin p → ι) (w : Fin r → ι) :
    profile (appendWord u w) = addMulti (profile u) (profile w) := by
  apply Subtype.ext
  exact multiplicity_appendWord u w

theorem symmetric_append_rep {p r : ℕ} {A : (Fin (p+r) → ι) → ℝ} (hA : Symmetric A)
    {a : Multi ι p} {c : Multi ι r} (u : {u // profile u = a}) (w : {w // profile w = c}) :
    A (appendWord u.val w.val) = A (representative (addMulti a c)).val := by
  apply symmetric_eq_of_profile_eq hA
  rw [profile_append, u.property, w.property, (representative _).property]

theorem contraction_chaos_profiles {p q r : ℕ}
    {A : (Fin (p+r) → ι) → ℝ} {B : (Fin (q+r) → ι) → ℝ}
    (hA : Symmetric A) (hB : Symmetric B) (x : ι → ℝ) :
    chaos (contract A B) x = ∑ y : WordBlock (ι := ι) p q r,
      (copies y.1 : ℝ) * (copies y.2.1 : ℝ) * (copies y.2.2 : ℝ) *
        A (representative (addMulti y.1 y.2.2)).val *
        B (representative (addMulti y.2.1 y.2.2)).val * raw (y.1.val+y.2.1.val) x := by
  rw [contraction_chaos_words, sum_profile, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Fintype.sum_prod_type]
  trans ∑ u : {u // profile u = a}, ∑ b : Multi ι q, ∑ v : {v // profile v = b},
      ∑ c : Multi ι r, ∑ w : {w // profile w = c},
      A (appendWord u.val w.val) * B (appendWord v.val w.val) *
        raw (multiplicity u.val + multiplicity v.val) x
  · refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [sum_profile]
    refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun v _ => ?_))
    apply sum_profile
  · simp_rw [symmetric_append_rep hA, symmetric_append_rep hB]
    have hu : ∀ (u : {u // profile u = a}), multiplicity u.val = a.val :=
      fun u => congrArg Subtype.val u.property
    have hv : ∀ (b : Multi ι q) (v : {v // profile v = b}), multiplicity v.val = b.val :=
      fun _ v => congrArg Subtype.val v.property
    simp only [hu, hv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (copies a : ℝ) * _ = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    change (copies a : ℝ) * ((copies b : ℝ) * _) = _
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    change (copies a : ℝ) * ((copies b : ℝ) * ((copies c : ℝ) * _)) = _
    ring

theorem contraction_block_count_add {p q r : ℕ}
    (a : Multi ι (p+r)) (b : Multi ι (q+r)) (c : Multi ι r)
    (u : Multi ι p) (v : Multi ι q) (ha : a.val = u.val+c.val) (hb : b.val = v.val+c.val) :
    ((p+r).choose r : ℝ) * ((q+r).choose r : ℝ) * (r.factorial : ℝ) * (copies u : ℝ) *
      (copies v : ℝ) * (copies c : ℝ) =
      (copies a : ℝ) * (copies b : ℝ) * pairWays a.val b.val c.val := by
  let w : (ι → ℕ) → ℝ := HermiteProduct.factorialWeight
  have hw := mul_pos (mul_pos (HermiteProduct.factorialWeight_pos u.val)
    (HermiteProduct.factorialWeight_pos v.val)) (HermiteProduct.factorialWeight_pos c.val)
  apply mul_right_cancel₀ hw.ne'
  have hpair := pairWays_factorial a.val b.val c.val u.val v.val ha hb
  have hd' : ((p+r).choose r : ℝ) * (r.factorial : ℝ) * (p.factorial : ℝ) = ((p+r).factorial : ℝ) := by
    rw [mul_assoc, mul_comm (r.factorial : ℝ), ← mul_assoc]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial p r
  have he' : ((q+r).choose r : ℝ) * (r.factorial : ℝ) * (q.factorial : ℝ) = ((q+r).factorial : ℝ) := by
    rw [mul_assoc, mul_comm (r.factorial : ℝ), ← mul_assoc]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial q r
  change _ * (w u.val * w v.val * w c.val) = _
  calc
    _ = (((p+r).choose r : ℝ) * ((q+r).choose r : ℝ)) *
        ((copies u : ℝ) * w u.val) * ((copies v : ℝ) * w v.val) *
        ((copies c : ℝ) * w c.val) * (r.factorial : ℝ) := by ring
    _ = ((p+r).factorial : ℝ) * ((q+r).factorial : ℝ) := by
      dsimp only [w]
      rw [copies_factorial u, copies_factorial v, copies_factorial c, ← hd', ← he']
      ring
    _ = _ := by
      rw [← copies_factorial a, ← copies_factorial b]
      calc
        _ = ((copies a : ℝ) * (copies b : ℝ)) *
            (HermiteProduct.factorialWeight a.val * HermiteProduct.factorialWeight b.val) := by ring
        _ = _ := by rw [← hpair]; ring

theorem wickBlock_eq_slotFactor_contract {p q r : ℕ}
    {A : (Fin (p+r) → ι) → ℝ} {B : (Fin (q+r) → ι) → ℝ}
    (hA : Symmetric A) (hB : Symmetric B) (x : ι → ℝ) :
    wickBlock A B x = slotFactor p q r * chaos (contract A B) x := by
  rw [contraction_chaos_profiles hA hB, Finset.mul_sum]
  unfold wickBlock
  apply Fintype.sum_equiv (blockEquiv (ι := ι) (p := p) (q := q) (r := r)).symm
  intro y
  obtain ⟨⟨u,v,c⟩, rfl⟩ := (blockEquiv (ι := ι) (p := p) (q := q) (r := r)).surjective y
  rw [Equiv.symm_apply_apply]
  let a := addMulti u c
  let b := addMulti v c
  let k : Pattern a.val b.val := ((blockForward (u,v,c) : ProfileBlock (ι := ι) p q r).2.2).val
  change amplitude A a * amplitude B b * (ways k : ℝ) * raw (residual k) x =
    slotFactor p q r * ((copies u : ℝ) * (copies v : ℝ) * (copies c : ℝ) *
      A (representative a).val * B (representative b).val * raw (u.val + v.val) x)
  have hr : residual k = u.val + v.val := by
    funext i
    change u.val i + c.val i + (v.val i + c.val i) - 2*c.val i = u.val i + v.val i
    omega
  have hw : (ways k : ℝ) = pairWays a.val b.val c.val := by
    unfold ways pairWays
    push_cast
    rfl
  rw [hr, hw, amplitude_eq_copies_mul hA, amplitude_eq_copies_mul hB]
  have hh := contraction_block_count_add a b c u v rfl rfl
  calc
    _ = ((copies a : ℝ) * (copies b : ℝ) * pairWays a.val b.val c.val) *
      (A (representative a).val * B (representative b).val * raw (u.val + v.val) x) := by ring
    _ = _ := by rw [← hh]; unfold slotFactor; ring

#print axioms wickBlock_eq_slotFactor_contract
end Green17.SymmetricChaos
