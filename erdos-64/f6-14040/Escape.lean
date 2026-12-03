import Orient
namespace F614040
def next (n i : Nat) := (i+1) % n
def prev (n i : Nat) := if i = 0 then n-1 else i-1

theorem orbitStep {n : Nat} (hn : 0 < n) (i d : Nat) (hi : i < n) :
    orbit (next n) d i = (i+d) % n := by
  induction d generalizing i with
  | zero => simp [orbit,Nat.mod_eq_of_lt hi]
  | succ d ih =>
    rw [orbit, ih (next n i) (Nat.mod_lt _ hn), next]
    rw [Nat.mod_add_mod]
    congr 1
    omega

theorem orbitBack {n : Nat} (hn : 0 < n) (i d : Nat) (hi : i < n) :
    orbit (prev n) d i = (i+d*(n-1)) % n := by
  have pm (j : Nat) (hj : j < n) : prev n j = (j+(n-1))%n := by
    by_cases hz : j=0
    · subst j; simp [prev, Nat.mod_eq_of_lt (show n-1<n by omega)]
    · have h := Nat.mod_eq_sub_mod (show n≤j+(n-1) by omega)
      rw [h, Nat.mod_eq_of_lt (show j+(n-1)-n < n by omega)]
      simp [prev,hz]
      omega
  induction d generalizing i with
  | zero => simp [orbit,Nat.mod_eq_of_lt hi]
  | succ d ih =>
    have hprev : prev n i < n := by rw [pm i hi]; exact Nat.mod_lt _ hn
    rw [orbit, ih (prev n i) hprev, pm i hi]
    rw [Nat.mod_add_mod, Nat.succ_mul]
    congr 1
    omega

theorem noCycleAllChosen {f : Nat → Nat} {n : Nat} (hn : 3 ≤ n) (x : Nat → Nat)
    (no2 : ∀ u, orbit f 2 u ≠ u) (non : ∀ u, orbit f n u ≠ u)
    (all : ∀ i, i < n → f (x i) = x (next n i) ∨ f (x i) = x (prev n i)) : False := by
  have pos : 0<n := by omega
  have hnxt (i : Nat) : next n i < n := Nat.mod_lt _ pos
  have hprv (i : Nat) (hi : i < n) : prev n i < n := by simp [prev]; split <;> omega
  have inv (i : Nat) (hi : i < n) : prev n (next n i) = i := by
    by_cases h : i+1<n
    · rw [next, Nat.mod_eq_of_lt h]
      simp [prev]
    · have h' : i+1=n := by omega
      simp [next,h',prev]
      omega
  have vin (i : Nat) (hi : i < n) : next n (prev n i) = i := by
    by_cases h : i=0
    · subst i
      simp [next,prev,show n-1+1=n by omega]
    · simp [next,prev,h,show i-1+1=i by omega,Nat.mod_eq_of_lt hi]
  have go (s b : Nat → Nat)
      (inside : ∀ i, i<n → s i<n) (back : ∀ i, i<n → b (s i)=i)
      (poss : ∀ i, i<n → f (x i) = x (s i) ∨ f (x i) = x (b i))
      (returns : orbit s n 0 = 0)
      (start : f (x 0) = x (s 0)) : False := by
    have goOn (i : Nat) (hi : i<n) (h : f (x i) = x (s i)) :
        f (x (s i))=x (s (s i)) := by
      rcases poss (s i) (inside i hi) with a|a
      · exact a
      · exfalso
        exact no2 (x i) (by simp [orbit,h,a,back i hi])
    have same (k i : Nat) (hi : i<n) (h : f (x i)=x (s i)) :
        orbit f k (x i)=x (orbit s k i) := by
      induction k generalizing i with
      | zero => rfl
      | succ k ih => simpa only [orbit,h] using ih (s i) (inside i hi) (goOn i hi h)
    apply non (x 0)
    simpa [returns] using same n 0 pos start
  rcases all 0 pos with h|h
  · exact go (next n) (prev n) (fun i _ => hnxt i) inv all
      (by simp [orbitStep pos 0 n pos]) h
  · exact go (prev n) (next n) hprv vin (fun i hi => (all i hi).symm)
      (by simp [orbitBack pos 0 n pos]) h
end F614040
