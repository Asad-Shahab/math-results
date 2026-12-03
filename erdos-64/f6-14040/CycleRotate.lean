import CycleProjection
namespace EG64

def cutShift (n k i : Nat) : Nat := if k+i < n then k+i else k+i-n

theorem cutShift_lt {n k i : Nat} (hk : k < n) (hi : i ≤ n) : cutShift n k i < n := by
  unfold cutShift; split <;> omega

theorem cutShift_inj {n k i j : Nat} (_hk : k < n) (hi : i < n) (hj : j < n)
    (h : cutShift n k i = cutShift n k j) : i = j := by
  unfold cutShift at h
  split at h <;> split at h <;> omega

theorem cutShift_succ {n k i : Nat} (hk : k < n) (hi : i < n) :
    cutShift n k (i+1) = cycNext n (cutShift n k i) := by
  unfold cutShift cycNext
  split <;> split <;> split <;> omega

theorem cutShift_self {n k : Nat} (_hk : k < n) : cutShift n k n = k := by
  unfold cutShift
  split <;> omega

theorem cutShift_zero {n k : Nat} (hk : k < n) : cutShift n k 0 = k := by
  unfold cutShift
  split <;> omega

theorem cutShift_before {n i : Nat} (hi : i < n) : cutShift n (cycNext n i) (n-1) = i := by
  unfold cycNext
  split
  all_goals unfold cutShift; split <;> omega

theorem ClosedSeq.wrap {A : Type} {R : A → A → Prop} {n} (c : ClosedSeq A R n)
    {i : Nat} (hi : i < n) : c.x (i+1) = c.x (cycNext n i) := by
  unfold cycNext
  split
  · rfl
  · have eq : i+1 = n := by omega
    rw [eq,c.close]

/-- Rotate a closed sequence to start immediately after the given edge. -/
def ClosedSeq.rotate {A : Type} {R : A → A → Prop} {n} (c : ClosedSeq A R n)
    (k : Nat) (hk : k < n) : ClosedSeq A R n where
  x := fun j => c.x (cutShift n k j)
  lengthAtLeastThree := c.lengthAtLeastThree
  close := by rw [cutShift_self hk,cutShift_zero hk]
  injective := by
    intro i j hi hj h
    exact cutShift_inj hk hi hj
      (c.injective _ _ (cutShift_lt hk (by omega)) (cutShift_lt hk (by omega)) h)
  adjacent := by
    intro i hi
    rw [cutShift_succ hk hi,← c.wrap (cutShift_lt hk (by omega))]
    exact c.adjacent _ (cutShift_lt hk (by omega))

theorem ClosedSeq.rotate_cut {A V : Type} {R : A → A → Prop} {n} (c : ClosedSeq A R n)
    (f : A → V) {k : Nat} (hk : k < n)
    (h : f (c.x k) ≠ f (c.x (k+1))) :
    let d := c.rotate (cycNext n k) (cycNext_lt (by omega))
    f (d.x (n-1)) ≠ f (d.x n) := by
  dsimp only [ClosedSeq.rotate]
  rw [cutShift_before hk,cutShift_self (cycNext_lt (by omega)),← c.wrap hk]
  exact h

theorem ClosedSeq.constant_base_of_no_cross {A V : Type} {R : A → A → Prop} {n}
    (c : ClosedSeq A R n) (f : A → V)
    (h : ∀ i, i < n → f (c.x i) = f (c.x (i+1))) :
    ∀ i, i ≤ n → f (c.x i) = f (c.x 0) := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    exact (h i (by omega)).symm.trans (ih (by omega))

def finToClosed {A : Type} {R : A → A → Prop} {n : Nat}
    (v : Fin n → A) (hn : 3 ≤ n) (hinj : ∀ i j, v i = v j → i = j)
    (hR : ∀ i, R (v i) (v (nextFin i))) : ClosedSeq A R n :=
  let x := fun i => if h : i < n then v ⟨i,h⟩ else v ⟨0,by omega⟩
  ⟨x,hn,by simp [x,show 0 < n by omega],
    by
      intro i j hi hj h
      simp only [x,hi,hj,dite_eq_left] at h
      exact congrArg Fin.val (hinj _ _ h),
    by
      intro i hi
      by_cases hnext : i+1 < n
      · simpa [x,hi,hnext,nextFin,cycNext] using hR ⟨i,hi⟩
      · simpa [x,hi,hnext,nextFin,cycNext] using hR ⟨i,hi⟩⟩

def Projection.toBase {A V : Type} {R : A → A → Prop}
    {B : V → V → Prop} {n : Nat} {x : Nat → A} {f : A → V}
    (p : Projection (n := n) x f R B) : ClosedSeq V B p.seg.m :=
  finToClosed (fun j => f (x (p.seg.pos j.val))) p.m_ge_three p.injective p.adjacent

end EG64
