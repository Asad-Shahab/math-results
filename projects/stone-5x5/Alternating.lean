import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace StoneFive
/-- Core coordinates are in cycle order; the exterior variable is separate. -/
structure V where
  x : ℝ
  y : ℝ
  z : ℝ
  w : ℝ

def NN (v : V) := 0 ≤ v.x ∧ 0 ≤ v.y ∧ 0 ≤ v.z ∧ 0 ≤ v.w

def core (c v q : V) (s : ℝ) : V :=
  ⟨v.y + c.x*s + q.x, -v.z + c.y*s + q.y,
   v.w + c.z*s + q.z, -v.x + c.w*s + q.w⟩

def outside (d v : V) (a s t : ℝ) :=
  d.x*v.x + d.y*v.y + d.z*v.z + d.w*v.w + a*s + t

def feasible (c d : V) (a : ℝ) (q : V) (t : ℝ) (v : V) (s : ℝ) :=
  NN v ∧ 0 ≤ s ∧ NN (core c v q s) ∧ 0 ≤ outside d v a s t

def comp (u v : V) :=
  u.x*v.x = 0 ∧ u.y*v.y = 0 ∧ u.z*v.z = 0 ∧ u.w*v.w = 0

def solution (c d : V) (a : ℝ) (q : V) (t : ℝ) (v : V) (s : ℝ) :=
  feasible c d a q t v s ∧ comp v (core c v q s) ∧ s * outside d v a s t = 0

def Q0 (c d : V) (a : ℝ) :=
  ∀ q t, (∃ v s, feasible c d a q t v s) → ∃ v s, solution c d a q t v s

def qa : V := ⟨-1,1,1,0⟩
def qb : V := ⟨1,0,-1,1⟩

private theorem gap {h j k r u v : ℝ} (hh : 0 ≤ h + r) (hv : 0 ≤ v)
    (hc : h * (-j + u) = 0) (hd : j * (v + k) = 0)
    (hr : r < 0) (hu : 0 < u) (hk : 0 < k) : False := by
  have hp : 0 < h := by linarith
  have hju := (mul_eq_zero.mp hc).resolve_left (ne_of_gt hp)
  have hj : 0 < j := by linarith
  exact (mul_pos hj (by linarith : 0 < v + k)).ne' hd

private theorem agap {c d v : V} {a t s : ℝ} (H : solution c d a qa t v s)
    (h0 : c.x*s - 1 < 0) (h1 : 0 < c.y*s + 1) (h2 : 0 < c.z*s + 1) : False := by
  rcases H with ⟨⟨hn,_,hw,_⟩,hc,_⟩
  exact gap (by simpa [core,qa,add_assoc,sub_eq_add_neg] using hw.1) hn.2.2.2
    (by simpa [core,qa,add_assoc] using hc.2.1)
    (by simpa [core,qa,add_assoc] using hc.2.2.1) h0 h1 h2

private theorem bgap {c d v : V} {a t s : ℝ} (H : solution c d a qb t v s)
    (h0 : c.z*s - 1 < 0) (h1 : 0 < c.w*s + 1) (h2 : 0 < c.x*s + 1) : False := by
  rcases H with ⟨⟨hn,_,hw,_⟩,hc,_⟩
  exact gap (by simpa [core,qb,add_assoc,sub_eq_add_neg] using hw.2.2.1) hn.2.1
    (by simpa [core,qb,add_assoc] using hc.2.2.2)
    (by simpa [core,qb,add_assoc] using hc.1) h0 h1 h2

private theorem forcedA {c d v : V} {a t s : ℝ} (H : solution c d a qa t v s) : 0 < s := by
  rcases lt_or_eq_of_le H.1.2.1 with h|h
  · exact h
  · subst s; exact (agap H (by simp) (by simp) (by simp)).elim

private theorem forcedB {c d v : V} {a t s : ℝ} (H : solution c d a qb t v s) : 0 < s := by
  rcases lt_or_eq_of_le H.1.2.1 with h|h
  · exact h
  · subst s; exact (bgap H (by simp) (by simp) (by simp)).elim

/-- Two explicit feasible right-hand sides constrain every Q₀ extension.
The four minor hypotheses are exterior pairs and vanishing exterior triples. -/
theorem positive_border (c d : V) (a : ℝ) (HQ : Q0 c d a) (ha : 0 ≤ a)
    (px : c.x*d.x ≤ 0) (pz : c.z*d.z ≤ 0)
    (tx : c.x*d.w = 0) (tz : c.z*d.y = 0) : 0 < c.x ∧ 0 < c.z := by
  obtain ⟨v,s,A⟩ := HQ qa (|d.y|+1) (by
    refine ⟨⟨0,1,0,0⟩,0,?_⟩
    simp [feasible, NN, core, qa, outside]
    linarith [neg_abs_le d.y])
  obtain ⟨v',s',B⟩ := HQ qb (|d.w|+1) (by
    refine ⟨⟨0,0,0,1⟩,0,?_⟩
    simp [feasible, NN, core, qb, outside]
    linarith [neg_abs_le d.w])
  have hs := forcedA A
  have hs' := forcedB B
  have hw : 0 ≤ c.w := by
    have h := A.1.2.2.1.2.2.2
    change 0 ≤ -v.x + c.w*s + 0 at h
    by_contra! hw
    linarith [mul_neg_of_neg_of_pos hw hs,A.1.1.1]
  have hy : 0 ≤ c.y := by
    have h := B.1.2.2.1.2.1
    change 0 ≤ -v'.z + c.y*s' + 0 at h
    by_contra! hy
    linarith [mul_neg_of_neg_of_pos hy hs',B.1.1.2.2.1]
  have noXZ (hx : c.x ≤ 0) (hz : 0 ≤ c.z) : False :=
    agap A (by linarith [mul_nonpos_of_nonpos_of_nonneg hx hs.le])
      (by linarith [mul_nonneg hy hs.le]) (by linarith [mul_nonneg hz hs.le])
  have noZX (hz : c.z ≤ 0) (hx : 0 ≤ c.x) : False :=
    bgap B (by linarith [mul_nonpos_of_nonpos_of_nonneg hz hs'.le])
      (by linarith [mul_nonneg hw hs'.le]) (by linarith [mul_nonneg hx hs'.le])
  by_cases hx : 0 < c.x
  · exact ⟨hx,lt_of_not_ge (fun hz => noZX hz hx.le)⟩
  · have hz : c.z < 0 := lt_of_not_ge (noXZ (le_of_not_gt hx))
    have hx' : c.x < 0 := lt_of_not_ge (noZX hz.le)
    have dy := (mul_eq_zero.mp tz).resolve_left hz.ne
    have dw := (mul_eq_zero.mp tx).resolve_left hx'.ne
    have dx : 0 ≤ d.x := by
      by_contra! h
      exact (not_lt_of_ge px) (mul_pos_of_neg_of_neg hx' h)
    have dz : 0 ≤ d.z := by
      by_contra! h
      exact (not_lt_of_ge pz) (mul_pos_of_neg_of_neg hz h)
    have hpos : 0 < outside d v a s (|d.y|+1) := by
      simp only [outside,dy,dw,zero_mul,add_zero,abs_zero,zero_add]
      linarith [mul_nonneg dx A.1.1.1,mul_nonneg dz A.1.1.2.2.1,mul_nonneg ha hs.le]
    exact ((mul_pos hs hpos).ne' A.2.2).elim

/-- After pivoting the four core coordinates and reordering them as (1,0,3,2). -/
def pivotC (c : V) : V := ⟨-c.x,c.w,-c.z,c.y⟩
def pivotD (d : V) : V := ⟨-d.z,d.y,-d.x,d.w⟩
def pivotA (c d : V) (a : ℝ) := a - (d.y*c.x - d.z*c.y + d.w*c.z - d.x*c.w)

/-- A real alternating-cycle extension and its PPT cannot both have Q₀
and the necessary order-one, order-two and order-three minor conditions. -/
theorem alternating_excluded (c d : V) (a : ℝ)
    (H : Q0 c d a) (Hp : Q0 (pivotC c) (pivotD d) (pivotA c d a))
    (ha : 0 ≤ a) (hap : 0 ≤ pivotA c d a)
    (px : c.x*d.x ≤ 0) (pz : c.z*d.z ≤ 0)
    (tx : c.x*d.w = 0) (tz : c.z*d.y = 0)
    (px' : (pivotC c).x*(pivotD d).x ≤ 0) (pz' : (pivotC c).z*(pivotD d).z ≤ 0)
    (tx' : (pivotC c).x*(pivotD d).w = 0) (tz' : (pivotC c).z*(pivotD d).y = 0)
    : False := by
  have h := (positive_border c d a H ha px pz tx tz).1
  have k := (positive_border _ _ _ Hp hap px' pz' tx' tz').1
  change 0 < -c.x at k
  linarith

#print axioms positive_border
#print axioms alternating_excluded

def swap (v : V) : V := ⟨v.y,v.x,v.w,v.z⟩

@[simp] private theorem twiceC (v : V) : pivotC (pivotC v) = v := by
  cases v; simp [pivotC]
@[simp] private theorem twiceD (v : V) : pivotD (pivotD v) = v := by
  cases v; simp [pivotD]
@[simp] private theorem twiceA (c d : V) (a : ℝ) :
    pivotA (pivotC c) (pivotD d) (pivotA c d a) = a := by
  simp only [pivotA,pivotC,pivotD]; ring

private theorem core_transport (c v q : V) (s : ℝ) :
    core (pivotC c) (swap (core c v q s)) (pivotC q) s = swap v := by
  simp only [core,swap,pivotC]
  congr 1 <;> ring

private theorem outside_transport (c d v q : V) (a s t : ℝ) :
    outside (pivotD d) (swap (core c v q s)) (pivotA c d a) s (pivotA q d t)
      = outside d v a s t := by
  simp only [outside,core,swap,pivotD,pivotA]; ring

private theorem swapNN {v : V} (h : NN v) : NN (swap v) :=
  ⟨h.2.1,h.1,h.2.2.2,h.2.2.1⟩

private theorem swapComp {u v : V} (h : comp u v) : comp (swap v) (swap u) := by
  exact ⟨by simpa [swap,mul_comm] using h.2.1,by simpa [swap,mul_comm] using h.1,
         by simpa [swap,mul_comm] using h.2.2.2,by simpa [swap,mul_comm] using h.2.2.1⟩

private theorem feasible_transport {c d q v : V} {a t s : ℝ}
    (F : feasible c d a q t v s) :
    feasible (pivotC c) (pivotD d) (pivotA c d a) (pivotC q) (pivotA q d t)
      (swap (core c v q s)) s := by
  exact ⟨swapNN F.2.2.1,F.2.1,by rw [core_transport]; exact swapNN F.1,
    by rw [outside_transport]; exact F.2.2.2⟩

private theorem solution_transport {c d q v : V} {a t s : ℝ}
    (S : solution c d a q t v s) :
    solution (pivotC c) (pivotD d) (pivotA c d a) (pivotC q) (pivotA q d t)
      (swap (core c v q s)) s := by
  exact ⟨feasible_transport S.1, by rw [core_transport]; exact swapComp S.2.1,
    by rw [outside_transport]; exact S.2.2⟩

theorem q0_pivot {c d : V} {a : ℝ} (H : Q0 c d a) :
    Q0 (pivotC c) (pivotD d) (pivotA c d a) := by
  intro q t hf
  obtain ⟨v,s,F⟩ := hf
  have Fin := feasible_transport F
  simp only [twiceA,twiceC,twiceD] at Fin
  obtain ⟨u,r,S⟩ := H _ _ ⟨_,_,Fin⟩
  have Sout := solution_transport S
  have ht := twiceA q (pivotD d) t
  simp only [twiceD] at ht
  simp only [twiceC,ht] at Sout
  exact ⟨_,_,Sout⟩

private theorem not_q0_nonneg_row (c d : V) (a : ℝ) (hd : NN d) (ha : 0 ≤ a) :
    ¬ Q0 c d a := by
  intro HQ
  obtain ⟨v,s,A⟩ := HQ qa (|d.y|+1) (by
    refine ⟨⟨0,1,0,0⟩,0,?_⟩
    simp [feasible, NN, core, qa, outside]
    linarith [neg_abs_le d.y])
  have hs := forcedA A
  have hpos : 0 < outside d v a s (|d.y|+1) := by
    unfold outside
    linarith [mul_nonneg hd.1 A.1.1.1,mul_nonneg hd.2.1 A.1.1.2.1,
      mul_nonneg hd.2.2.1 A.1.1.2.2.1,mul_nonneg hd.2.2.2 A.1.1.2.2.2,
      mul_nonneg ha hs.le,abs_nonneg d.y]
  exact (mul_pos hs hpos).ne' A.2.2

/-- For *all* real border coefficients, the two diagonal inequalities, two
exterior pair inequalities, and two zero exterior triples alone force failure of Q₀.
The PPT's Q₀ invariance is proved above from the feasible and complementary pairs. -/
theorem alternating_not_Q0 (c d : V) (a : ℝ)
    (ha : 0 ≤ a) (hap : 0 ≤ pivotA c d a)
    (px : c.x*d.x ≤ 0) (pz : c.z*d.z ≤ 0)
    (tx : c.x*d.w = 0) (tz : c.z*d.y = 0) : ¬ Q0 c d a := by
  intro H
  obtain ⟨hx,hz⟩ := positive_border c d a H ha px pz tx tz
  have dw := (mul_eq_zero.mp tx).resolve_left hx.ne'
  have dy := (mul_eq_zero.mp tz).resolve_left hz.ne'
  have dx : d.x ≤ 0 := by
    by_contra! h; exact (not_lt_of_ge px) (mul_pos hx h)
  have dz : d.z ≤ 0 := by
    by_contra! h; exact (not_lt_of_ge pz) (mul_pos hz h)
  exact not_q0_nonneg_row (pivotC c) (pivotD d) (pivotA c d a) ⟨neg_nonneg.mpr dz,dy.ge,neg_nonneg.mpr dx,dw.ge⟩ hap (q0_pivot H)

/-- The negation of Q₀ gives an actual feasible, unsolvable right-hand side. -/
theorem alternating_witness (c d : V) (a : ℝ)
    (ha : 0 ≤ a) (hap : 0 ≤ pivotA c d a)
    (px : c.x*d.x ≤ 0) (pz : c.z*d.z ≤ 0)
    (tx : c.x*d.w = 0) (tz : c.z*d.y = 0) :
    ∃ q t, (∃ v s, feasible c d a q t v s) ∧ ¬ ∃ v s, solution c d a q t v s := by
  classical
  have h := alternating_not_Q0 c d a ha hap px pz tx tz
  unfold Q0 at h
  push Not at h ⊢
  exact h

#print axioms alternating_witness
#print axioms q0_pivot
#print axioms alternating_not_Q0


/-- The concrete real 5 by 5 matrix for this normal form. -/
def mat (c d : V) (a : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0,1,0,0,c.x; 0,0,-1,0,c.y; 0,0,0,1,c.z; -1,0,0,0,c.w; d.x,d.y,d.z,d.w,a]

def minor2 (M : Matrix (Fin 5) (Fin 5) ℝ) (i j : Fin 5) : ℝ :=
  ( !![M i i,M i j; M j i,M j j] : Matrix (Fin 2) (Fin 2) ℝ).det

def minor3 (M : Matrix (Fin 5) (Fin 5) ℝ) (i j k : Fin 5) : ℝ :=
  ( !![M i i,M i j,M i k; M j i,M j j,M j k; M k i,M k j,M k k]
    : Matrix (Fin 3) (Fin 3) ℝ).det

def smallMinors (M : Matrix (Fin 5) (Fin 5) ℝ) : Prop :=
  (∀ i, 0 ≤ M i i) ∧ (∀ i j, 0 ≤ minor2 M i j) ∧ (∀ i j k, 0 ≤ minor3 M i j k)

/-- The actual nonnegative principal minors of orders at most three in the two
frames suffice for the explicit real LCP to admit a feasible, unsolvable RHS. -/
theorem alternating_witness_of_minors (c d : V) (a : ℝ)
    (h : smallMinors (mat c d a))
    (k : smallMinors (mat (pivotC c) (pivotD d) (pivotA c d a))) :
    ∃ q t, (∃ v s, feasible c d a q t v s) ∧ ¬ ∃ v s, solution c d a q t v s := by
  have h0 := h.2.1 0 4
  have h2 := h.2.1 2 4
  have t0 := h.2.2 3 0 4
  have t2 := h.2.2 1 2 4
  have u0 := k.2.2 3 0 4
  have u2 := k.2.2 1 2 4
  simp [minor2,mat,Matrix.det_fin_two] at h0 h2
  simp [minor3,mat,Matrix.det_fin_three,pivotC,pivotD] at t0 t2 u0 u2
  apply alternating_witness c d a (h.1 4) (k.1 4)
  · linarith
  · linarith
  · linarith
  · linarith

#print axioms alternating_witness_of_minors


def pack (v : V) (s : ℝ) : Fin 5 → ℝ := ![v.x,v.y,v.z,v.w,s]

def unpack (v : Fin 5 → ℝ) : V := ⟨v 0,v 1,v 2,v 3⟩

private theorem pack_unpack (v : Fin 5 → ℝ) : pack (unpack v) (v 4) = v := by
  funext i
  fin_cases i <;> rfl

def slacks (M : Matrix (Fin 5) (Fin 5) ℝ) (q z : Fin 5 → ℝ) : Fin 5 → ℝ :=
  fun i => (M.mulVec z) i + q i

def matrixFeasible (M : Matrix (Fin 5) (Fin 5) ℝ) (q z : Fin 5 → ℝ) :=
  (∀ i, 0 ≤ z i) ∧ ∀ i, 0 ≤ slacks M q z i

def matrixSolution (M : Matrix (Fin 5) (Fin 5) ℝ) (q z : Fin 5 → ℝ) :=
  matrixFeasible M q z ∧ ∀ i, z i * slacks M q z i = 0

private theorem slack_eq (c d v q : V) (a t s : ℝ) :
    slacks (mat c d a) (pack q t) (pack v s)
      = pack (core c v q s) (outside d v a s t) := by
  funext i
  fin_cases i <;> simp [slacks,mat,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,pack,core,outside]
  all_goals ring

private theorem feasible_matrix_iff (c d v q : V) (a t s : ℝ) :
    matrixFeasible (mat c d a) (pack q t) (pack v s) ↔ feasible c d a q t v s := by
  simp only [matrixFeasible,slack_eq]
  simp [feasible,NN,pack,Fin.forall_fin_succ]
  aesop

private theorem solution_matrix_iff (c d v q : V) (a t s : ℝ) :
    matrixSolution (mat c d a) (pack q t) (pack v s) ↔ solution c d a q t v s := by
  simp only [matrixSolution,feasible_matrix_iff,slack_eq,solution]
  simp [comp,pack,Fin.forall_fin_succ]
  aesop

/-- In standard matrix notation there is a concrete five-vector q with a feasible
point and *no* nonnegative complementary solution. -/
theorem alternating_matrix_witness (c d : V) (a : ℝ)
    (h : smallMinors (mat c d a))
    (k : smallMinors (mat (pivotC c) (pivotD d) (pivotA c d a))) :
    ∃ q : Fin 5 → ℝ, (∃ z, matrixFeasible (mat c d a) q z) ∧
      ¬ ∃ z, matrixSolution (mat c d a) q z := by
  obtain ⟨q,t,⟨v,s,F⟩,H⟩ := alternating_witness_of_minors c d a h k
  refine ⟨pack q t, ⟨pack v s,(feasible_matrix_iff _ _ _ _ _ _ _).2 F⟩,?_⟩
  rintro ⟨z,S⟩
  rw [← pack_unpack z] at S
  exact H ⟨_,_,(solution_matrix_iff _ _ _ _ _ _ _).1 S⟩

#print axioms alternating_matrix_witness

/-- Matrix witness from the six scalar consequences of the principal minor identities. -/
theorem alternating_matrix_witness_of_border (c d : V) (a : ℝ)
    (ha : 0 ≤ a) (hap : 0 ≤ pivotA c d a)
    (px : c.x*d.x ≤ 0) (pz : c.z*d.z ≤ 0)
    (tx : c.x*d.w = 0) (tz : c.z*d.y = 0) :
    ∃ q : Fin 5 → ℝ, (∃ z, matrixFeasible (mat c d a) q z) ∧
      ¬ ∃ z, matrixSolution (mat c d a) q z := by
  obtain ⟨q,t,⟨v,s,F⟩,H⟩ := alternating_witness c d a ha hap px pz tx tz
  refine ⟨pack q t, ⟨pack v s,(feasible_matrix_iff _ _ _ _ _ _ _).2 F⟩,?_⟩
  rintro ⟨z,S⟩
  rw [← pack_unpack z] at S
  exact H ⟨_,_,(solution_matrix_iff _ _ _ _ _ _ _).1 S⟩

#print axioms alternating_matrix_witness_of_border

end StoneFive
