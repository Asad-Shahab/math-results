module
public import Green17.FiniteClusterCover
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Fintype.Pi

/-! An explicit unit-width floor grid supplies the bounded-overlap cover
for qualitative low-dimensional near-pair clustering. -/
public section
open scoped BigOperators
namespace Green17
open Classical

@[expose] noncomputable def floorGridIndex {X J : Type*}
    (F : X → J → ℝ) (D : ℝ) (x : X) : J → ℤ :=
  fun i => ⌊F x i / D⌋

@[expose] noncomputable def floorGridCell {X J : Type*}
    [Fintype X] [Fintype J] (F : X → J → ℝ) (D : ℝ) (z : J → ℤ) : Finset X :=
  Finset.univ.filter fun x => ∀ i, floorGridIndex F D x i ∈ Finset.Icc (z i-1) (z i+1)

theorem mem_floorGridCell {X J : Type*} [Fintype X] [Fintype J]
    (F : X → J → ℝ) (D : ℝ) (z : J → ℤ) (x : X) :
    x ∈ floorGridCell F D z ↔ ∀ i, z i-1 ≤ floorGridIndex F D x i ∧
      floorGridIndex F D x i ≤ z i+1 := by
  simp [floorGridCell]

theorem floorGrid_close_pair {X J : Type*} [Fintype X] [Fintype J]
    (F : X → J → ℝ) (D : ℝ) (hD : 0 < D) (x y : X)
    (h : ∑ i, (F x i-F y i)^2 ≤ D^2) :
    x ∈ floorGridCell F D (floorGridIndex F D x) ∧
      y ∈ floorGridCell F D (floorGridIndex F D x) := by
  rw [mem_floorGridCell,mem_floorGridCell]
  refine ⟨fun i => ⟨by omega,by omega⟩,?_⟩
  intro i
  have hsq : (F x i-F y i)^2 ≤ D^2 :=
    (Finset.single_le_sum (f := fun j => (F x j-F y j)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans h
  have ha : |F x i-F y i| ≤ D := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hD.le
    rwa [sq_abs]
  obtain ⟨hl,hu⟩ := abs_le.mp ha
  have h1 : F x i / D ≤ F y i / D + 1 := by
    apply (div_le_iff₀ hD).2
    rw [add_mul,div_mul_cancel₀ _ hD.ne',one_mul]
    linarith
  have h2 : F y i / D ≤ F x i / D + 1 := by
    apply (div_le_iff₀ hD).2
    rw [add_mul,div_mul_cancel₀ _ hD.ne',one_mul]
    linarith
  have h3 := Int.floor_mono h1
  have h4 := Int.floor_mono h2
  rw [Int.floor_add_one] at h3 h4
  change ⌊F x i / D⌋ - 1 ≤ ⌊F y i / D⌋ ∧ ⌊F y i / D⌋ ≤ ⌊F x i / D⌋ + 1
  omega

theorem floorGrid_cover_multiplicity {X J : Type*} [Fintype X] [Fintype J]
    (F : X → J → ℝ) (D : ℝ) (T : Finset (J → ℤ)) (x : X) :
    (T.filter fun z => x ∈ floorGridCell F D z).card ≤ 3^Fintype.card J := by
  let b := floorGridIndex F D x
  let V (i : J) : Finset ℤ := Finset.Icc (b i-1) (b i+1)
  let U := T.filter fun z => x ∈ floorGridCell F D z
  let e (z : ↥U) : (i : J) → ↥(V i) := fun i => ⟨z.val i,by
    have hx := (Finset.mem_filter.mp z.property).2
    obtain ⟨h1,h2⟩ := (mem_floorGridCell F D z.val x).mp hx i
    change z.val i ∈ Finset.Icc (b i-1) (b i+1)
    rw [Finset.mem_Icc]
    change z.val i-1 ≤ b i at h1
    change b i ≤ z.val i+1 at h2
    omega⟩
  have hi : Function.Injective e := by
    intro p q h
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun h i)
  have hc := Fintype.card_le_of_injective e hi
  rw [Fintype.card_coe,Fintype.card_pi] at hc
  have hh (i : J) : Fintype.card (↥(V i)) = 3 := by
    rw [Fintype.card_coe,Int.card_Icc]
    have h : (b i+1+1-(b i-1)) = 3 := by omega
    rw [h]
    rfl
  simpa [hh] using hc

theorem floorGrid_diameter {X J : Type*} [Fintype X] [Fintype J]
    (F : X → J → ℝ) (D : ℝ) (hD : 0 < D) (z : J → ℤ)
    (x y : X) (hx : x ∈ floorGridCell F D z) (hy : y ∈ floorGridCell F D z) :
    (∑ i, (F x i-F y i)^2) ≤ (Fintype.card J:ℝ)*(3*D)^2 := by
  calc
    _ ≤ ∑ _ : J, (3*D)^2 := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨h1,h2⟩ := (mem_floorGridCell F D z x).mp hx i
      obtain ⟨h3,h4⟩ := (mem_floorGridCell F D z y).mp hy i
      change z i-1 ≤ ⌊F x i / D⌋ at h1
      change ⌊F x i / D⌋ ≤ z i+1 at h2
      change z i-1 ≤ ⌊F y i / D⌋ at h3
      change ⌊F y i / D⌋ ≤ z i+1 at h4
      have h1' : (z i : ℝ)-1 ≤ (⌊F x i/D⌋ : ℝ) := by exact_mod_cast h1
      have h2' : (⌊F x i/D⌋ : ℝ) ≤ (z i:ℝ)+1 := by exact_mod_cast h2
      have h3' : (z i : ℝ)-1 ≤ (⌊F y i/D⌋ : ℝ) := by exact_mod_cast h3
      have h4' : (⌊F y i/D⌋ : ℝ) ≤ (z i:ℝ)+1 := by exact_mod_cast h4
      have hxlo := h1'.trans (Int.floor_le (F x i/D))
      have hylo := h3'.trans (Int.floor_le (F y i/D))
      have hxhi : F x i/D ≤ (z i:ℝ)+2 := by linarith [Int.lt_floor_add_one (F x i/D)]
      have hyhi : F y i/D ≤ (z i:ℝ)+2 := by linarith [Int.lt_floor_add_one (F y i/D)]
      have hd : |F x i-F y i| ≤ 3*D := by
        apply abs_le.mpr
        have hxy : (F x i-F y i)/D ≤ 3 := by rw [sub_div]; linarith
        have hyx : (F y i-F x i)/D ≤ 3 := by rw [sub_div]; linarith
        constructor <;> linarith [(div_le_iff₀ hD).mp hxy,(div_le_iff₀ hD).mp hyx]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hd 2
    _ = _ := by simp [nsmul_eq_mul]

theorem near_pair_floorGrid_cluster {X J : Type*}
    [Fintype X] [DecidableEq X] [Fintype J]
    (μ : X → ℝ) (ν : X × X → ℝ) (F : X → J → ℝ) (D c ε : ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1) (hν : ∀ x, 0 ≤ ν x)
    (hD : 0 < D) (hc : 0 < c) (hε : 0 < ε)
    (hsmall : ∀ A : Finset X, finitePairEventMass ν (fun x => x.1 ∈ A ∧ x.2 ∈ A) ≤
      (finiteSubsetMass μ A)^(1+c))
    (hnear : ε ≤ finitePairEventMass ν (fun x => (∑ i, (F x.1 i-F x.2 i)^2) ≤ D^2)) :
    ∃ A : Finset X, (ε/(3:ℝ)^Fintype.card J)^(1/c) ≤ finiteSubsetMass μ A ∧
      ∀ x ∈ A, ∀ y ∈ A, (∑ i, (F x i-F y i)^2) ≤ (Fintype.card J:ℝ)*(3*D)^2 := by
  let T := Finset.univ.image (floorGridIndex F D)
  obtain ⟨z,_,hz⟩ := finite_cluster_mass_of_cover μ ν hμ hμ1 hν T (floorGridCell F D)
    (fun x => (∑ i, (F x.1 i-F x.2 i)^2) ≤ D^2) (3^Fintype.card J) c ε
    (by positivity) hc hε (fun x => by
      have H := floorGrid_cover_multiplicity F D T x
      have HR := (Nat.cast_le (α := ℝ)).mpr H
      push_cast at HR
      convert HR using 2
      congr 1
      ext z
      simp only [Finset.mem_filter])
    (fun x hx => ⟨floorGridIndex F D x.1,Finset.mem_image_of_mem _ (Finset.mem_univ _),
      floorGrid_close_pair F D hD x.1 x.2 hx⟩)
    (fun z _ => hsmall (floorGridCell F D z)) hnear
  exact ⟨floorGridCell F D z,hz,fun x hx y hy => floorGrid_diameter F D hD z x y hx hy⟩

end Green17
#print axioms Green17.near_pair_floorGrid_cluster
