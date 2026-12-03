import Gadget
namespace F614040
open EG19980
theorem noWalkChecked {r b k : Nat} (x : Nat → Nat) (ps : List Nat)
    (budget : k < b)
    (test : checkCycles r b (x 0::ps) = true)
    (e : ∀ i, i < k → x (i+1) ∈ Hn (x i))
    (fresh : ∀ i, i < k → x (i+1) ∉ x 0::ps)
    (inj : ∀ i j, i ≤ k → j ≤ k → x i = x j → i = j)
    (close : r ∈ Hn (x k))
    (len : k + 1 + ps.length = 4 ∨ k + 1 + ps.length = 8) : False := by
  induction k generalizing b x ps with
  | zero =>
    cases b with
    | zero => omega
    | succ b =>
      unfold checkCycles at test
      have left := (Bool.and_eq_true_iff.mp test).1
      simp [close] at left
      omega
  | succ k ih =>
    cases b with
    | zero => omega
    | succ b =>
      unfold checkCycles at test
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
theorem noBadGadgetCycle (x : Nat → Nat) (n : Nat) (len : n = 4 ∨ n = 8)
    (root : x 0 < 15)
    (e : ∀ i, i < n → x (i+1) ∈ Hn (x i))
    (inj : ∀ i j, i < n → j < n → x i = x j → i = j)
    (close : x n = x 0) : False := by
  refine noWalkChecked x [] (k:=n-1) (b:=8) (r:=x 0) (by omega)
    ((List.all_eq_true.mp noCyclesData) _ (List.mem_range.mpr root))
    (fun i hi => e i (by omega)) ?_ (fun i j hi hj same => inj i j (by omega) (by omega) same) ?_ ?_
  · intro i hi hm
    have he := inj (i+1) 0 (by omega) (by omega) (by simpa using hm)
    omega
  · have hh := e (n-1) (by omega)
    rwa [show n-1+1=n by omega, close] at hh
  · simp
    omega
end F614040
namespace F614040
open EG19980
theorem gadgetLipschitz (i x y : Nat) (hi : i < 3) (hy : y < 15)
    (edge : x ∈ Hn y) : getD i x ≤ getD i y + 1 := by
  have atPort := (List.all_eq_true.mp distData) i (List.mem_range.mpr hi)
  have hshape := (List.all_eq_true.mp degrees) y (List.mem_range.mpr hy)
  have mutually := Bool.and_eq_true_iff.mp ((List.all_eq_true.mp (Bool.and_eq_true_iff.mp hshape).2) x edge)
  have hx : x < 15 := (of_decide_eq_true mutually.1 : x < 15 ∧ x ≠ y).1
  have atX := (List.all_eq_true.mp (Bool.and_eq_true_iff.mp atPort).2) x (List.mem_range.mpr hx)
  have step := (List.all_eq_true.mp atX) y (List.contains_iff_mem.mp mutually.2)
  exact of_decide_eq_true step

theorem distanceBound (i : Nat) (hi : i < 3) (x : Nat → Nat) (steps : Nat)
    (inside : ∀ k, k < steps → x k < 15)
    (edge : ∀ k, k < steps → x (k+1) ∈ Hn (x k)) :
    getD i (x steps) ≤ getD i (x 0) + steps := by
  induction steps with
  | zero => simp
  | succ k ih =>
    have h := ih (fun j hj => inside j (by omega)) (fun j hj => edge j (by omega))
    have hs := gadgetLipschitz i (x (k+1)) (x k) hi (inside k (by omega)) (edge k (by omega))
    omega

def portIndex (w : Nat) : Nat := if w=14 then 0 else if w=7 then 1 else 2

theorem portDistances (a b : Nat) (ha : a ∈ ports) (hb : b ∈ ports) (hne : a ≠ b) :
    portIndex a < 3 ∧ getD (portIndex a) a = 0 ∧
    (if a = 14 ∨ b = 14 then 3 else 5) ≤ getD (portIndex a) b := by
  simp [ports] at ha hb
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;> first | contradiction | decide

theorem betweenPorts (x : Nat → Nat) (k : Nat)
    (first : x 0 ∈ ports) (last : x k ∈ ports) (diff : x 0 ≠ x k)
    (inside : ∀ j, j < k → x j < 15)
    (edge : ∀ j, j < k → x (j+1) ∈ Hn (x j)) :
    (if x 0 = 14 ∨ x k = 14 then 3 else 5) ≤ k := by
  have facts := portDistances _ _ first last diff
  have hd := distanceBound (portIndex (x 0)) facts.1 x k inside edge
  rw [facts.2.1, Nat.zero_add] at hd
  exact Nat.le_trans facts.2.2 hd
end F614040
