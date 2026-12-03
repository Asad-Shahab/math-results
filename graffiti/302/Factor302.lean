import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Bits

/-! Quantitative factor-two sharpness family for the parameters of Graffiti.pc 302.
The finite counterexample of vjdad4m (2026-11-26) predates this investigation. -/
namespace Factor302
open SimpleGraph Finset

def Total {V : Type*} (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ x, ∃ y ∈ D, G.Adj x y
noncomputable def gammaT {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ D : Finset V, Total G D ∧ D.card = k}

noncomputable def evenCount {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  (univ.filter (fun x => Even (G.dist v x))).card
noncomputable def minEven {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf (Set.range (evenCount G))
noncomputable def localInd {V : Type*} (H : SimpleGraph V) (v : V) : ℕ :=
  (H.induce (H.neighborSet v)).indepNum
noncomputable def frequency {V : Type*} [Fintype V] (H : SimpleGraph V) : ℕ := by
  classical exact (univ.filter (fun v => ∀ w, localInd H w ≤ localInd H v)).card

private theorem local_witness {A : Type*} [Fintype A] (H : SimpleGraph A) (v : A) :
    ∃ s : Finset A, (∀ u∈s, H.Adj v u) ∧ H.IsIndepSet s ∧ s.card=localInd H v := by
  classical
  obtain ⟨t,ht⟩ := (H.induce (H.neighborSet v)).exists_isNIndepSet_indepNum
  let emb := Function.Embedding.subtype (· ∈ H.neighborSet v)
  refine ⟨t.map emb,?_,?_,(card_map ..).trans ht.card_eq⟩
  · intro u hu
    obtain ⟨a,_,rfl⟩ := mem_map.mp hu
    exact a.property
  · intro u hu w hw hne
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hu
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hw
    exact ht.isIndepSet ha hb (fun h => hne (congrArg emb h))

private theorem local_lower {A : Type*} [Fintype A] (H : SimpleGraph A) (v : A)
    (s : Finset A) (hn : ∀ u∈s, H.Adj v u) (hi : H.IsIndepSet s) : s.card ≤ localInd H v := by
  classical
  let emb : ↥s ↪ H.neighborSet v := ⟨fun u => ⟨u.val,hn _ u.property⟩,
    fun _ _ h => Subtype.ext (congrArg (fun a : H.neighborSet v => a.val) h)⟩
  let t := univ.map emb
  have indep : (H.induce (H.neighborSet v)).IsIndepSet t := by
    intro a ha b hb ne
    obtain ⟨u,_,rfl⟩ := mem_map.mp ha
    obtain ⟨w,_,rfl⟩ := mem_map.mp hb
    exact hi u.property w.property (fun h => ne (congrArg emb (Subtype.ext h)))
  simpa [localInd,t] using indep.card_le_indepNum

private theorem unique_frequency {A : Type*} [Fintype A] (H : SimpleGraph A) (r : A)
    (h : ∀ v, localInd H r ≤ localInd H v → v=r) : frequency H = 1 := by
  classical
  have mx (v : A) : localInd H v ≤ localInd H r := by
    by_contra! lt
    have eq := h v lt.le
    rw [eq] at lt
    exact lt_irrefl _ lt
  have eq : (univ.filter (fun v => ∀ w, localInd H w ≤ localInd H v)) = {r} := by
    ext v
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    exact ⟨fun hv => h _ (hv r),fun eq => eq ▸ mx⟩
  unfold frequency
  simpa using congrArg Finset.card eq

/-- The vertices r,y,t and m labelled copies of the five ports p,e,q,a,b. -/
inductive V (m : ℕ)
  | r | y | t | p (i : Fin m) | e (i : Fin m) | q (i : Fin m) | a (i : Fin m) | b (i : Fin m)
  deriving DecidableEq, Fintype
open V
variable {m : ℕ}
private def coreP : V m → Prop
  | y | a _ | b _ => True
  | _ => False
private def arc : V m → V m → Prop
  | r, p _ | y, t | y, p _ => True
  | p i, e j | e i, q j | e i, a j | q i, b j => i=j
  | _, _ => False
def family (m : ℕ) : SimpleGraph (V m) where
  Adj x z := (coreP x ∧ coreP z ∧ x ≠ z) ∨ arc x z ∨ arc z x
  symm := ⟨by intro x z; grind⟩
  loopless := ⟨by intro x; cases x <;> simp [arc]⟩

private def level : V m → ℕ
  | r => 0
  | p _ => 1
  | y | e _ => 2
  | t | q _ | a _ | b _ => 3

private lemma down (i : Fin m) (x : V m) (h : x≠r) :
    ∃ z, (family m).Adj x z ∧ level z+1=level x := by
  cases x with
  | r => exact (h rfl).elim
  | p j => exact ⟨r,Or.inr (.inr trivial),rfl⟩
  | e j => exact ⟨p j,Or.inr (.inr rfl),rfl⟩
  | y => exact ⟨p i,Or.inr (.inl trivial),rfl⟩
  | t => exact ⟨y,Or.inr (.inr trivial),rfl⟩
  | q j => exact ⟨e j,Or.inr (.inr rfl),rfl⟩
  | a j => exact ⟨e j,Or.inr (.inr rfl),rfl⟩
  | b j => exact ⟨y,Or.inl ⟨trivial,trivial,by simp⟩,rfl⟩

private lemma paths (i : Fin m) (x : V m) : ∃ w : (family m).Walk x r, w.length=level x := by
  induction h : level x generalizing x with
  | zero =>
    have eq : x=r := by cases x <;> simp_all [level]
    subst x
    exact ⟨.nil,rfl⟩
  | succ k ih =>
    obtain ⟨z,xz,lev⟩ := down i x (by rintro rfl; simp [level] at h)
    obtain ⟨w,hw⟩ := ih z (by omega)
    exact ⟨.cons xz w,by simp [hw]⟩

theorem connected (hm : 0 < m) : (family m).Connected := by
  let i : Fin m := ⟨0,hm⟩
  let : Nonempty (V m) := ⟨r⟩
  exact ⟨fun x z => (paths i x).choose.reachable.trans (paths i z).choose.reachable.symm⟩

private lemma root_dist (hm : 0 < m) (x : V m) : (family m).dist r x = level x := by
  have lip {u v : V m} (adj : (family m).Adj u v) : level u ≤ level v+1 := by
    cases u <;> cases v <;> simp_all [family,arc,coreP,level]
  have lower {u : V m} (w : (family m).Walk u r) : level u ≤ w.length := by
    generalize eq : (r : V m) = endpt at w
    induction w with
    | nil => rw [←eq]; exact Nat.zero_le _
    | cons uv _ ih => have h := ih eq; have := lip uv; simp; omega
  rw [dist_comm]
  obtain ⟨w,hw⟩ := paths ⟨0,hm⟩ x
  obtain ⟨v,hv⟩ := (connected hm).exists_walk_length_eq_dist x r
  exact le_antisymm (hw ▸ dist_le w) (hv ▸ lower v)

private def group (u : V m) (f g : Fin m → V m) : Finset (V m) :=
  insert u ((univ.image f) ∪ (univ.image g))

private lemma group_card (u : V m) (f g : Fin m → V m)
    (hf : Function.Injective f) (hg : Function.Injective g) (dif : ∀ i j, f i ≠ g j)
    (nf : ∀ i, u≠f i) (ng : ∀ i, u≠g i) : (group u f g).card=2*m+1 := by
  have dis : Disjoint (univ.image f) (univ.image g) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    obtain ⟨j,_,eq⟩ := mem_image.mp hz'
    exact dif i j eq.symm
  have absent : u∉univ.image f ∪ univ.image g := by
    simp only [mem_union,mem_image,mem_univ,true_and,not_or]
    exact ⟨fun ⟨i,hi⟩ => nf i hi.symm,fun ⟨i,hi⟩ => ng i hi.symm⟩
  simp [group,card_insert_of_notMem absent,card_union_of_disjoint dis,card_image_of_injective _ hf,
    card_image_of_injective _ hg,two_mul]

private def D : Finset (V m) := group y p e
private def P : Finset (V m) := group t e q
private def K : Finset (V m) := group y a b

private lemma D_card : (D : Finset (V m)).card=2*m+1 :=
  group_card _ _ _ (fun _ _ h => V.p.inj h) (fun _ _ h => V.e.inj h) (by simp) (by simp) (by simp)
private lemma P_card : (P : Finset (V m)).card=2*m+1 :=
  group_card _ _ _ (fun _ _ h => V.e.inj h) (fun _ _ h => V.q.inj h) (by simp) (by simp) (by simp)
private lemma K_card : (K : Finset (V m)).card=2*m+1 :=
  group_card _ _ _ (fun _ _ h => V.a.inj h) (fun _ _ h => V.b.inj h) (by simp) (by simp) (by simp)

theorem min_even_le (hm : 0<m) : minEven (family m) ≤ m+2 := by
  classical
  have eq : (univ.filter (fun x => Even ((family m).dist r x))) =
      insert r (insert y (univ.image (@e m))) := by
    ext x
    cases x <;> simp [root_dist hm,level] <;> decide
  have left := Nat.sInf_le (s:=Set.range (evenCount (family m))) ⟨r,rfl⟩
  change minEven (family m) ≤ evenCount (family m) r at left
  unfold evenCount at left
  rw [eq] at left
  simpa [card_image_of_injective _ (show Function.Injective (@e m) from fun _ _ h => V.e.inj h),
    Nat.add_assoc] using left

/-- The unique demand whose open neighborhood can contain a given vertex. -/
private def owner : V m → V m
  | p i | q i | a i => e i
  | e i | b i => q i
  | _ => t

private lemma owns {x w : V m} (hx : x∈P) (adj : (family m).Adj x w) : owner w = x := by
  cases x <;> simp [P,group] at hx <;> cases w <;> simp_all [owner,family,arc,coreP,eq_comm]

theorem gamma_eq (hm : 0<m) : gammaT (family m)=2*m+1 := by
  classical
  let i : Fin m := ⟨0,hm⟩
  have tc : Total (family m) D := by
    intro x
    cases x with
    | r => exact ⟨p i,by simp [D,group],Or.inr (.inl trivial)⟩
    | y => exact ⟨p i,by simp [D,group],Or.inr (.inl trivial)⟩
    | t => exact ⟨y,by simp [D,group],Or.inr (.inr trivial)⟩
    | p j => exact ⟨y,by simp [D,group],Or.inr (.inr trivial)⟩
    | e j => exact ⟨p j,by simp [D,group],Or.inr (.inr rfl)⟩
    | q j => exact ⟨e j,by simp [D,group],Or.inr (.inr rfl)⟩
    | a j => exact ⟨y,by simp [D,group],Or.inl ⟨trivial,trivial,by simp⟩⟩
    | b j => exact ⟨y,by simp [D,group],Or.inl ⟨trivial,trivial,by simp⟩⟩
  have mem : 2*m+1 ∈ {k | ∃ U : Finset (V m), Total (family m) U ∧ U.card=k} := ⟨D,tc,D_card⟩
  apply le_antisymm (Nat.sInf_le mem)
  obtain ⟨U,tu,size⟩ := Nat.sInf_mem (s:={k | ∃ U : Finset (V m), Total (family m) U ∧ U.card=k}) ⟨_,mem⟩
  choose f fu fa using tu
  have inj : ((P : Finset (V m)) : Set (V m)).InjOn f := by
    intro x hx z hz eq
    exact (owns hx (fa x)).symm.trans ((congrArg owner eq).trans (owns hz (fa z)))
  have sub : P.image f ⊆ U := by
    intro u hu
    obtain ⟨z,_,rfl⟩ := mem_image.mp hu
    exact fu z
  have h := card_le_card sub
  rw [card_image_of_injOn inj,P_card] at h
  exact size ▸ h

private def bucket : V m → Finset (V m)
  | r => insert r (univ.image p)
  | t => {t,y}
  | p i => {p i,r,y,e i}
  | e i => {e i,p i,q i,a i}
  | q i => {q i,e i,b i}
  | _ => ∅

private lemma outside_bucket (hm : 3≤m) {u : V m} (out : u∉K) :
    (bucket u).card < 2*m+1 ∧ ∀ v, u=v ∨ (family m).Adj u v → v∈bucket u := by
  constructor
  · cases u <;> simp [K,group] at out
    case r =>
      have h := card_insert_le (r : V m) (univ.image p)
      rw [card_image_of_injective _ (show Function.Injective (@p m) from fun _ _ h => V.p.inj h)] at h
      simp only [card_univ,Fintype.card_fin] at h
      change (insert r (univ.image (@p m))).card < 2*m+1
      omega
    all_goals simp [bucket]; omega
  · intro v hv
    cases u <;> simp [K,group] at out <;> cases v <;> simp_all [family,bucket,arc,coreP,eq_comm]

theorem frequency_eq (hm : 3≤m) : frequency (family m)ᶜ=1 := by
  classical
  have ck : (family m).IsClique (K : Finset (V m)) := by
    intro x hx z hz ne
    have hc {w : V m} (hw : w∈K) : coreP w := by cases w <;> simp_all [K,group,coreP]
    exact Or.inl ⟨hc hx,hc hz,ne⟩
  have rk : ∀ u∈K, (family m)ᶜ.Adj r u := by intro u hu; cases u <;> simp_all [K,group,compl_adj,family,arc,coreP]
  have only {v : V m} (h : ∀ u∈K, (family m)ᶜ.Adj v u) : v=r := by
    have hy := h y (by simp [K,group])
    cases v with
    | r => rfl
    | y => exact (hy.ne rfl).elim
    | t | p _ | a _ | b _ => simp [compl_adj,family,arc,coreP] at hy
    | e j => have z := h (a j) (by simp [K,group]); simp [compl_adj,family,arc,coreP] at z
    | q j => have z := h (b j) (by simp [K,group]); simp [compl_adj,family,arc,coreP] at z
  apply unique_frequency _ r
  intro v hv
  have lo := local_lower (family m)ᶜ r K rk ((family m).isIndepSet_compl.mpr ck)
  obtain ⟨s,hn,hi,eq⟩ := local_witness (family m)ᶜ v
  have cs := (family m).isIndepSet_compl.mp hi
  have large := (lo.trans hv).trans_eq eq.symm
  have sub : s ⊆ K := by
    intro u hu
    by_contra out
    obtain ⟨small,all⟩ := outside_bucket hm out
    have inb : s ⊆ bucket u := by
      intro w hw
      by_cases uw : u=w
      · exact all w (.inl uw)
      · exact all w (.inr (cs hu hw uw))
    have bad := large.trans (card_le_card inb)
    rw [K_card] at bad
    omega
  obtain rfl := eq_of_subset_of_card_le sub large
  exact only hn

/-- Each constant below two fails, even for the enlarged denominator from #302. -/
theorem sharp (c : ℝ) (hc : c<2) :
    ∃ m : ℕ, 3≤m ∧ (family m).Connected ∧
      c * ((minEven (family m) : ℝ) + frequency (family m)ᶜ) < gammaT (family m) ∧
      c * (minEven (family m) : ℝ) < gammaT (family m) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (5/(2-c))
  let m := k+3
  have hm : 3 ≤ m := by dsimp [m]; omega
  have hm' : 0<m := by omega
  refine ⟨m,hm,connected hm',?_⟩
  rw [frequency_eq hm,gamma_eq hm']
  push_cast
  have bound : (minEven (family m) : ℝ) ≤ (m : ℝ)+2 := by exact_mod_cast min_even_le hm'
  have mp : (0:ℝ)≤m := Nat.cast_nonneg _
  have pos : 0<2-c := by linarith
  have gap := (div_lt_iff₀ pos).mp hk
  have mk : (k:ℝ) ≤ m := by exact_mod_cast (by dsimp [m]; omega : k≤m)
  have gap' := mul_le_mul_of_nonneg_right mk pos.le
  by_cases cp : 0≤c
  · have weighted := mul_le_mul_of_nonneg_left bound cp
    constructor <;> nlinarith
  · have epos : (0:ℝ) ≤ minEven (family m) := Nat.cast_nonneg _
    have neg := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge cp) epos
    constructor <;> nlinarith

/-- Exactly 5m+3 vertices, so the separating graphs have unbounded order. -/
theorem order (m : ℕ) : Fintype.card (V m)=5*m+3 := by
  let enc : V m → Fin 3 ⊕ (Fin 5 × Fin m)
    | r => .inl 0
    | y => .inl 1
    | t => .inl 2
    | p i => .inr (0,i)
    | e i => .inr (1,i)
    | q i => .inr (2,i)
    | a i => .inr (3,i)
    | b i => .inr (4,i)
  let dec : Fin 3 ⊕ (Fin 5 × Fin m) → V m
    | .inl 0 => r
    | .inl 1 => y
    | .inl 2 => t
    | .inr (0,i) => p i
    | .inr (1,i) => e i
    | .inr (2,i) => q i
    | .inr (3,i) => a i
    | .inr (4,i) => b i
  let bij : V m ≃ Fin 3 ⊕ (Fin 5 × Fin m) := {
    toFun := enc
    invFun := dec
    left_inv := fun x => by cases x <;> rfl
    right_inv := fun x => by
      rcases x with j|⟨j,i⟩
      · have hj : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2 := by decide
        rcases hj j with rfl|rfl|rfl <;> rfl
      · have hj : ∀ j : Fin 5, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by decide
        rcases hj j with rfl|rfl|rfl|rfl|rfl <;> rfl }
  simpa [Fintype.card_sum,Fintype.card_prod,Nat.add_comm] using Fintype.card_congr bij

/-- A universal multiplier for the original two-term denominator must be at least two. -/
theorem necessary (c : ℝ)
    (h : ∀ (A : Type) [Fintype A] (G : SimpleGraph A), 2 < Fintype.card A → G.Connected →
      (gammaT G : ℝ) ≤ c * ((minEven G : ℝ) + frequency Gᶜ)) : 2 ≤ c := by
  by_contra! hc
  obtain ⟨m,_,con,bad,_⟩ := sharp c hc
  exact (not_lt_of_ge (h (V m) (family m) (by rw [order]; omega) con)) bad

#print axioms necessary
#print axioms connected
#print axioms gamma_eq
#print axioms min_even_le
#print axioms frequency_eq
#print axioms sharp
end Factor302
