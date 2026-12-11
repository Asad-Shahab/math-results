module
public import Green17.VotingConsistency
public import Mathlib.Data.Finset.Max

/-! Finite coordinate-wise votes with an explicit source for each chosen
label (in particular they preserve every pointwise restriction on labels). -/
public section
open scoped BigOperators
namespace Green17
namespace FiniteVote
open Classical VotingBessel
variable {A I L : Type*} [Fintype A] [Nonempty A]

@[expose] noncomputable def localCost (w : A → ℝ) (b : I → A → Bool)
    (E : A → Prop) (F : I → A → L) (d : L → L → ℝ)
    (i : I) (a : A) : ℝ :=
  avg w (fun x => indicator E x * bit b i x * d (F i a) (F i x))

theorem exists_vote_source (w : A → ℝ) (b : I → A → Bool)
    (E : A → Prop) (F : I → A → L) (d : L → L → ℝ) (i : I) :
    ∃ a, ∀ x, localCost w b E F d i a ≤ localCost w b E F d i x := by
  obtain ⟨a, _, ha⟩ := Finset.exists_min_image Finset.univ (localCost w b E F d i)
    Finset.univ_nonempty
  exact ⟨a,fun x => ha x (Finset.mem_univ _)⟩

@[expose] noncomputable def source (w : A → ℝ) (b : I → A → Bool)
    (E : A → Prop) (F : I → A → L) (d : L → L → ℝ) (i : I) : A :=
  Classical.choose (exists_vote_source w b E F d i)

@[expose] noncomputable def vote (w : A → ℝ) (b : I → A → Bool)
    (E : A → Prop) (F : I → A → L) (d : L → L → ℝ) (i : I) : L :=
  F i (source w b E F d i)

theorem vote_optimal (w : A → ℝ) (b : I → A → Bool)
    (E : A → Prop) (F : I → A → L) (d : L → L → ℝ) (i : I) (a : A) :
    avg w (fun x => indicator E x * bit b i x * d (vote w b E F d i) (F i x)) ≤
      avg w (fun x => indicator E x * bit b i x * d (F i a) (F i x)) :=
  Classical.choose_spec (exists_vote_source w b E F d i) a

theorem vote_preserves (w : A → ℝ) (b : I → A → Bool)
    (E : A → Prop) (F : I → A → L) (d : L → L → ℝ)
    (Q : I → L → Prop) (h : ∀ i a, Q i (F i a)) (i : I) :
    Q i (vote w b E F d i) := h i _

#print axioms vote_optimal
end FiniteVote
end Green17
