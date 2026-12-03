import Reach
namespace F614040
theorem side_of_walk {nbr} (x : Nat → Nat) (k d p : Nat)
    (hlen : k ≤ d)
    (edge : ∀ i, i < k → x (i+1) ∈ nbr (x i))
    (initial : 0 < k → x 1 ≠ p)
    (noBack : ∀ i, i+2 ≤ k → x (i+2) ≠ x i) :
    Side nbr d p (x 0) (x k) := by
  induction k generalizing d p x with
  | zero => exact Side.here _ _ _
  | succ k ih =>
    cases d with
    | zero => omega
    | succ d =>
      apply Side.step (edge 0 (by omega)) (initial (by omega))
      exact ih (fun i => x (i+1)) d (x 0) (by omega)
        (fun i hi => edge (i+1) (by omega))
        (fun _ => noBack 0 (by omega))
        (fun i hi => noBack (i+1) (by omega))

theorem noShortCycle {nbr : Nat → List Nat}
    (n : Nat) (small : n ≤ 15) (big : 3 ≤ n) (x : Nat → Nat)
    (sym : ∀ i, i < n → x i ∈ nbr (x (i+1)))
    (e : ∀ i, i < n → x (i+1) ∈ nbr (x i))
    (inj : ∀ i j, i < n → j < n → x i = x j → i = j)
    (closed : x n = x 0)
    (cert : reach nbr 7 (x 0) (x 1) &&& reach nbr 7 (x 1) (x 0) = 0) : False := by
  let m := min (n-1) 8
  have mlo : 1 ≤ m := by dsimp [m]; omega
  have mhi : m < n := by dsimp [m]; omega
  have ml : m-1 ≤ 7 := by dsimp [m]; omega
  have mr : n-m ≤ 7 := by dsimp [m]; omega
  apply disjointSide cert
  · have ha := side_of_walk (fun i => x (i+1)) (m-1) 7 (x 0) ml
      (fun i hi => e (i+1) (by omega))
      (fun hk hbad => by have hh := inj 2 0 (by omega) (by omega) hbad; omega)
      (fun i hi hbad => by have hh := inj (i+2+1) (i+1) (by omega) (by omega) hbad; omega)
    dsimp at ha
    rw [show m-1+1=m by omega] at ha
    exact ha
  · have ha := side_of_walk (fun i => x (n-i)) (n-m) 7 (x 1) mr
      (fun i hi => by
        have hh := sym (n-(i+1)) (by omega)
        rwa [show n-(i+1)+1=n-i by omega] at hh)
      (fun _ hbad => by have hh := inj (n-1) 1 (by omega) (by omega) hbad; omega)
      (fun i hi hbad => by
        by_cases hz : i = 0
        · subst i
          simp only [Nat.zero_add, Nat.sub_zero] at hbad
          rw [closed] at hbad
          have hh := inj (n-2) 0 (by omega) (by omega) hbad
          omega
        · have hh := inj (n-(i+2)) (n-i) (by omega) (by omega) hbad
          omega)
    dsimp at ha
    rw [closed, show n-(n-m)=m by omega] at ha
    exact ha
end F614040
