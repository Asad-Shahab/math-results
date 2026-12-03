import GadgetProof
namespace F614040.Mixed
open EG19980

def h7 : List (List Nat) := [[2, 4], [7, 2, 3], [1, 0, 4], [7, 1, 14], [0, 14, 2], [], [], [1, 3], [], [], [], [], [], [], [3, 4]]
def shortSlot (w : Nat) : Bool := ([0,1,2,3,4,7,14] : List Nat).contains w
def permitted (s : Bool) (w : Nat) : Bool := !s || shortSlot w
def inside (s : Bool) (w : Nat) : List Nat := if s then h7[w]! else Hn w
def h7Dist : List (List Nat) := [[2, 2, 2, 1, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0], [3, 1, 2, 1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2], [0, 2, 1, 3, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0, 2]]
def dist (s : Bool) (k w : Nat) : Nat := if s then (h7Dist[k]!)[w]! else getD k w

def localCheck (s : Bool) : Bool :=
  (List.range 15).all (fun w => if permitted s w then
     decide ((inside s w).length = ds w ∧ (inside s w).Nodup) &&
     (inside s w).all (fun z => decide (z < 15 ∧ z ≠ w) && permitted s z && (inside s z).contains w)
   else true)

theorem localCheck_ok (s : Bool) : localCheck s = true := by
  cases s <;> decide_cbv

theorem localShape (s : Bool) {w : Nat} (hw : w < 15) (hp : permitted s w = true) :
    ((inside s w).length = ds w ∧ (inside s w).Nodup) ∧
      (∀ z, z ∈ inside s w → (z < 15 ∧ z ≠ w) ∧ permitted s z = true ∧ w ∈ inside s z) := by
  have h := (List.all_eq_true.mp (localCheck_ok s)) w (List.mem_range.mpr hw)
  simp only [hp, ↓reduceIte] at h
  refine ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp h).1, ?_⟩
  intro z hz
  have q := Bool.and_eq_true_iff.mp ((List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2) z hz)
  exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp q.1).1,
    (Bool.and_eq_true_iff.mp q.1).2, List.contains_iff_mem.mp q.2⟩

theorem ports_allowed (s : Bool) {w : Nat} (h : w ∈ ports) : permitted s w = true := by
  simp [ports] at h
  rcases h with rfl|rfl|rfl <;> cases s <;> decide

theorem localDistance (s : Bool) (i x y : Nat) (hi : i < 3) (hy : y < 15)
    (hs : permitted s y = true) (he : x ∈ inside s y) : dist s i x ≤ dist s i y + 1 := by
  have ok : ∀ b : Bool, ((List.range 3).all fun k =>
      (List.range 15).all fun w => if permitted b w then
      (inside b w).all fun z => decide (dist b k z ≤ dist b k w + 1) else true) = true := by
    intro b
    cases b <;> decide_cbv
  have h := (List.all_eq_true.mp ((List.all_eq_true.mp (ok s)) i (List.mem_range.mpr hi)))
    y (List.mem_range.mpr hy)
  simp only [hs, ↓reduceIte] at h
  exact of_decide_eq_true ((List.all_eq_true.mp h) x he)

theorem localPortZero (s : Bool) (w : Nat) (h : w ∈ ports) : dist s (portIndex w) w = 0 := by
  simp [ports] at h
  rcases h with rfl|rfl|rfl <;> cases s <;> decide

theorem localPortIndex (w : Nat) (h : w ∈ ports) : portIndex w < 3 := by
  simp [ports] at h
  rcases h with rfl|rfl|rfl <;> decide

theorem localPortCharge (s : Bool) (a b : Nat) (ha : a ∈ ports) (hb : b ∈ ports) (hne : a ≠ b) :
    (if s then (if a = 14 ∨ b = 14 then 3 else 4)
      else (if a = 14 ∨ b = 14 then 4 else 6)) ≤ dist s (portIndex a) b + 1 := by
  simp [ports] at ha hb
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;> first | contradiction | cases s <;> decide

def checkLocalCycles (s : Bool) (r : Nat) : Nat → List Nat → Bool
  | 0, _ => true
  | _+1, [] => true
  | n+1, v::ps => (! (decide ((v::ps).length = 4 ∨ (v::ps).length = 8) && (inside s v).contains r)) &&
     (inside s v).all (fun w => if (v::ps).contains w then true else checkLocalCycles s r n (w::v::ps))
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 2000000 in
theorem noLocalCycleData (s : Bool) : (List.range 15).all (fun r => checkLocalCycles s r 8 [r]) = true := by
  cases s <;> decide_cbv

theorem noWalkChecked {s : Bool} {r b k : Nat} (x : Nat → Nat) (ps : List Nat)
    (budget : k < b)
    (test : checkLocalCycles s r b (x 0::ps) = true)
    (e : ∀ i, i < k → x (i+1) ∈ inside s (x i))
    (fresh : ∀ i, i < k → x (i+1) ∉ x 0::ps)
    (inj : ∀ i j, i ≤ k → j ≤ k → x i = x j → i = j)
    (close : r ∈ inside s (x k))
    (len : k + 1 + ps.length = 4 ∨ k + 1 + ps.length = 8) : False := by
  induction k generalizing b x ps with
  | zero =>
    cases b with
    | zero => omega
    | succ b =>
      unfold checkLocalCycles at test
      have left := (Bool.and_eq_true_iff.mp test).1
      simp [close] at left
      omega
  | succ k ih =>
    cases b with
    | zero => omega
    | succ b =>
      unfold checkLocalCycles at test
      have h := (List.all_eq_true.mp (Bool.and_eq_true_iff.mp test).2) (x 1) (e 0 (by omega))
      have nf : (x 0::ps).contains (x 1) = false :=
        Bool.eq_false_iff.mpr (fun ht => fresh 0 (by omega) (List.contains_iff_mem.mp ht))
      simp only [nf,Bool.false_eq_true, ↓reduceIte] at h
      refine ih (fun j => x (j+1)) (x 0::ps) (by omega) h ?_ ?_ ?_ close ?_
      · exact fun i hi => e (i+1) (by omega)
      · intro i hi hmem
        rcases List.mem_cons.mp hmem with heq|hm
        · have := inj (i+1+1) 1 (by omega) (by omega) heq
          omega
        · exact fresh (i+1) (by omega) hm
      · intro i j hi hj same
        have := inj (i+1) (j+1) (by omega) (by omega) same
        omega
      · simp
        omega
theorem noBadLocalCycle (s : Bool) (x : Nat → Nat) (n : Nat) (len : n = 4 ∨ n = 8)
    (root : x 0 < 15)
    (e : ∀ i, i < n → x (i+1) ∈ inside s (x i))
    (inj : ∀ i j, i < n → j < n → x i = x j → i = j)
    (close : x n = x 0) : False := by
  refine noWalkChecked x [] (k:=n-1) (b:=8) (r:=x 0) (by omega)
    ((List.all_eq_true.mp (noLocalCycleData s)) _ (List.mem_range.mpr root))
    (fun i hi => e i (by omega)) ?_ (fun i j hi hj same => inj i j (by omega) (by omega) same) ?_ ?_
  · intro i hi hm
    have he := inj (i+1) 0 (by omega) (by omega) (by simpa using hm)
    omega
  · have hh := e (n-1) (by omega)
    rwa [show n-1+1=n by omega, close] at hh
  · simp
    omega
end F614040.Mixed
