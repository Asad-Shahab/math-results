module
public import Green17.SymmetricChaos

public section
open scoped BigOperators
namespace Green17.SymmetricChaos
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d e : ℕ}

omit [Fintype ι] in
theorem multiplicity_reindex {p q : ℕ} (σ : Fin p ≃ Fin q) (u : Fin q → ι) :
    multiplicity (u ∘ σ) = multiplicity u := by
  funext i
  let e : {s : Fin p // (u ∘ σ) s = i} ≃ {s : Fin q // u s = i} :=
    σ.subtypeEquiv (fun _ => Iff.rfl)
  simpa only [multiplicity] using Fintype.card_congr e

@[expose] def appendWord (u : Fin d → ι) (v : Fin e → ι) : Fin (d+e) → ι :=
  Sum.elim u v ∘ finSumFinEquiv.symm

@[expose] def appendWordEquiv :
    (Fin d → ι) × (Fin e → ι) ≃ (Fin (d+e) → ι) where
  toFun uv := appendWord uv.1 uv.2
  invFun w :=
    (fun i => w (finSumFinEquiv (Sum.inl i)), fun j => w (finSumFinEquiv (Sum.inr j)))
  left_inv uv := by ext i <;> simp [appendWord]
  right_inv w := by
    funext i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
    cases j <;> simp [appendWord]

omit [Fintype ι] in
theorem multiplicity_appendWord (u : Fin d → ι) (v : Fin e → ι) :
    multiplicity (appendWord u v) = multiplicity u + multiplicity v := by
  funext i
  let p : Fin d ⊕ Fin e → Prop := fun s => Sum.elim u v s = i
  let es : {s : Fin (d+e) // appendWord u v s = i} ≃ {s // p s} :=
    finSumFinEquiv.symm.subtypeEquiv (fun _ => Iff.rfl)
  let ep : {s // p s} ≃ ({s // u s = i} ⊕ {t // v t = i}) := {
    toFun s := match s with
      | ⟨Sum.inl x, hx⟩ => Sum.inl ⟨x, hx⟩
      | ⟨Sum.inr y, hy⟩ => Sum.inr ⟨y, hy⟩
    invFun s := match s with
      | Sum.inl x => ⟨Sum.inl x.val, x.property⟩
      | Sum.inr y => ⟨Sum.inr y.val, y.property⟩
    left_inv s := by rcases s with ⟨x,hx⟩; cases x <;> rfl
    right_inv s := by cases s <;> rfl }
  simpa only [multiplicity, Pi.add_apply] using
    (Fintype.card_congr (es.trans ep)).trans Fintype.card_sum

theorem realize_multiplicity (a : ι → ℕ) (ha : ∑ i, a i = d) :
    ∃ u : Fin d → ι, multiplicity u = a := by
  classical
  have hx : Fintype.card (Fin d) = Fintype.card (Σ i, Fin (a i)) := by
    simpa only [Fintype.card_fin, Fintype.card_sigma] using ha.symm
  let e : Fin d ≃ (Σ i, Fin (a i)) := Fintype.equivOfCardEq hx
  refine ⟨fun s => (e s).1, ?_⟩
  funext i
  let e₁ : {s : Fin d // (e s).1 = i} ≃ {p : (Σ i, Fin (a i)) // p.1 = i} :=
    e.subtypeEquiv (fun _ => Iff.rfl)
  let e₂ : {p : (Σ i, Fin (a i)) // p.1 = i} ≃ Fin (a i) := {
    toFun p := p.property ▸ p.val.2
    invFun j := ⟨⟨i, j⟩, rfl⟩
    left_inv p := by rcases p with ⟨⟨j,k⟩,h⟩; cases h; rfl
    right_inv j := rfl }
  simpa only [multiplicity] using
    (Fintype.card_congr (e₁.trans e₂)).trans (Fintype.card_fin _)

theorem mem_image_multiplicity_iff (a : ι → ℕ) :
    a ∈ Finset.univ.image (multiplicity (d := d)) ↔ (∑ i, a i) = d := by
  constructor
  · intro h
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h
    exact multiplicity_total u
  · intro h
    obtain ⟨u, hu⟩ := realize_multiplicity a h
    exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, hu⟩

@[expose] noncomputable def pairWays (a b c : ι → ℕ) : ℝ :=
  ∏ i, ((c i).factorial * (a i).choose (c i) * (b i).choose (c i) : ℝ)

omit [DecidableEq ι] in
theorem pairWays_factorial (a b c u v : ι → ℕ) (ha : a = u+c)
    (hb : b = v+c) :
    pairWays a b c * HermiteProduct.factorialWeight u * HermiteProduct.factorialWeight v *
      HermiteProduct.factorialWeight c =
      HermiteProduct.factorialWeight a * HermiteProduct.factorialWeight b := by
  unfold pairWays HermiteProduct.factorialWeight
  simp only [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have hai : c i ≤ a i := by rw [ha]; exact Nat.le_add_left _ _
  have hbi : c i ≤ b i := by rw [hb]; exact Nat.le_add_left _ _
  have ha' : a i - c i = u i := by rw [ha]; exact Nat.add_sub_cancel _ _
  have hb' : b i - c i = v i := by rw [hb]; exact Nat.add_sub_cancel _ _
  have ha'' := Nat.choose_mul_factorial_mul_factorial hai
  have hb'' := Nat.choose_mul_factorial_mul_factorial hbi
  rw [ha'] at ha''
  rw [hb'] at hb''
  have haR : ((a i).choose (c i) : ℝ) * ((c i).factorial : ℝ) * ((u i).factorial : ℝ) =
      ((a i).factorial : ℝ) := by exact_mod_cast ha''
  have hbR : ((b i).choose (c i) : ℝ) * ((c i).factorial : ℝ) * ((v i).factorial : ℝ) =
      ((b i).factorial : ℝ) := by exact_mod_cast hb''
  rw [← haR, ← hbR]
  ring

theorem contraction_block_count {d e r : ℕ} (hd : r ≤ d) (he : r ≤ e)
    (a : Multi ι d) (b : Multi ι e) (c : Multi ι r)
    (u : Multi ι (d-r)) (v : Multi ι (e-r)) (ha : a.val = u.val+c.val) (hb : b.val = v.val+c.val) :
    (d.choose r : ℝ) * (e.choose r : ℝ) * (r.factorial : ℝ) * (copies u : ℝ) *
      (copies v : ℝ) * (copies c : ℝ) =
      (copies a : ℝ) * (copies b : ℝ) * pairWays a.val b.val c.val := by
  let w : (ι → ℕ) → ℝ := HermiteProduct.factorialWeight
  have hw := mul_pos (mul_pos (HermiteProduct.factorialWeight_pos u.val)
    (HermiteProduct.factorialWeight_pos v.val)) (HermiteProduct.factorialWeight_pos c.val)
  apply mul_right_cancel₀ hw.ne'
  have hpair := pairWays_factorial a.val b.val c.val u.val v.val ha hb
  have hd' : (d.choose r : ℝ) * (r.factorial : ℝ) * ((d-r).factorial : ℝ) = (d.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hd
  have he' : (e.choose r : ℝ) * (r.factorial : ℝ) * ((e-r).factorial : ℝ) = (e.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial he
  change _ * (w u.val * w v.val * w c.val) = _
  calc
    _ = ((d.choose r : ℝ) * (e.choose r : ℝ)) *
        ((copies u : ℝ) * w u.val) * ((copies v : ℝ) * w v.val) *
        ((copies c : ℝ) * w c.val) * (r.factorial : ℝ) := by ring
    _ = (d.factorial : ℝ) * (e.factorial : ℝ) := by
      dsimp only [w]
      rw [copies_factorial u, copies_factorial v, copies_factorial c, ← hd', ← he']
      ring
    _ = _ := by
      rw [← copies_factorial a, ← copies_factorial b]
      calc
        _ = ((copies a : ℝ) * (copies b : ℝ)) *
            (HermiteProduct.factorialWeight a.val * HermiteProduct.factorialWeight b.val) := by ring
        _ = _ := by rw [← hpair]; ring

#print axioms contraction_block_count
end Green17.SymmetricChaos
