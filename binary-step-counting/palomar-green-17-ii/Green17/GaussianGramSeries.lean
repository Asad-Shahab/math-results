module
public import Green17.GaussianL2GramTransfer

public section
open Filter
open scoped Topology BigOperators InnerProductSpace
namespace Green17.SymmetricChaos

variable {J E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private theorem gramSeries_finset_sum [DecidableEq J] {G : Type*} [AddCommGroup G] [Module ℝ G]
    (s : Finset J) (b : J → ℝ) (v : Unit ⊕ J → G) :
    (∑ j ∈ insert (Sum.inl ()) (s.map ⟨Sum.inr, Sum.inr_injective⟩),
        (Sum.elim (fun _ : Unit => (-1:ℝ)) b) j • v j) =
      (∑ j ∈ s, b j • v (.inr j)) - v (.inl ()) := by
  have hn : (Sum.inl () : Unit ⊕ J) ∉ s.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    simp
  rw [Finset.sum_insert hn,Finset.sum_map]
  simp only [Sum.elim_inl,neg_smul,one_smul,Function.Embedding.coeFn_mk,Sum.elim_inr]
  abel

/-- Convert an actual convergent Hilbert expansion to the Gaussian
realizations in the other space, by exact finite Gram norm identities. -/
theorem gramSeries_hasSum_transfer (x : Unit ⊕ J → E) (y : Unit ⊕ J → F)
    (h : ∀ i j, ⟪x i,x j⟫_ℝ = ⟪y i,y j⟫_ℝ) (b : J → ℝ)
    (hx : HasSum (fun j => b j • x (.inr j)) (x (.inl ()))) :
    HasSum (fun j => b j • y (.inr j)) (y (.inl ())) := by
  classical
  let e : J ↪ Unit ⊕ J := ⟨Sum.inr, Sum.inr_injective⟩
  let β : Unit ⊕ J → ℝ := Sum.elim (fun _ => -1) b
  have hn (s : Finset J) :
      ‖(∑ j ∈ s, b j • y (.inr j)) - y (.inl ())‖ =
      ‖(∑ j ∈ s, b j • x (.inr j)) - x (.inl ())‖ := by
    have H := finiteLinearCombination_norm_eq x y h (insert (.inl ()) (s.map e)) β
    change ‖∑ j ∈ insert (.inl ()) (s.map ⟨Sum.inr,Sum.inr_injective⟩),
        (Sum.elim (fun _ : Unit => (-1:ℝ)) b) j • x j‖ =
      ‖∑ j ∈ insert (.inl ()) (s.map ⟨Sum.inr,Sum.inr_injective⟩),
        (Sum.elim (fun _ : Unit => (-1:ℝ)) b) j • y j‖ at H
    rw [gramSeries_finset_sum s b x,gramSeries_finset_sum s b y] at H
    exact H.symm
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.1 hx ε hε] with s hs
  rwa [dist_eq_norm, hn, ← dist_eq_norm]

#print axioms gramSeries_hasSum_transfer
end Green17.SymmetricChaos
