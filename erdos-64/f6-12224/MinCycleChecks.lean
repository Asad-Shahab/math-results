import CycleSplit
namespace F614040
open EG64

theorem halfPairCost {n d : Nat} (c : ClosedSeq V B n)
    (nlen : n=2*(d+1)) (pd : 0<d)
    (min : ∀ i, 0<i → i<n → (c.x 0).val < (c.x i).val)
    (check : checkHalves (c.x 0).val d = true) :
    pairCharge (c.x 0).val (halfF (fun i => (c.x i).val) d)
      (halfR (fun i => (c.x i).val) n d) ≥ 65 := by
  let x : Nat → Nat := fun i => (c.x i).val
  let y : Nat → Nat := fun i => x (n-i)
  have cl : x n = x 0 := congrArg Fin.val c.close
  have inject (i j : Nat) (hi : i<n) (hj : j<n) (h : x i=x j) : i=j :=
    c.injective i j hi hj (Fin.ext h)
  change 65 ≤ pairCharge (x 0) (halfF x d) (halfF y d)
  apply joinedCost (x 0) d (halfF x d) (halfF y d)
    (tailLower x d) (tailLower y d) check
  · intro hc
    apply halvesSound (x 0) d (58-3*d) x rfl
    · intro i hi
      exact c.adjacent i (by omega)
    · intro i hi
      exact min (i+1) (by omega) (by omega)
    · intro i hi h
      have q := inject (i+2) i (by omega) (by omega) h
      omega
    · exact hc
  · intro hc
    apply halvesSound (x 0) d (58-3*d) y (by simpa [y] using cl)
    · intro i hi
      let j := n-(i+1)
      have he := bSym (c.adjacent j (by unfold j; omega))
      change x j ∈ nbr (x (j+1)) at he
      have e : j+1=n-i := by unfold j; omega
      rw [e] at he
      exact he
    · intro i hi
      exact min (n-(i+1)) (by omega) (by omega)
    · intro i hi h
      change x (n-(i+2)) = x (n-i) at h
      by_cases hz : i=0
      · subst i
        simp only [Nat.zero_add,Nat.sub_zero] at h
        rw [cl] at h
        have q := inject (n-2) 0 (by omega) (by omega) h
        omega
      · have q := inject (n-(i+2)) (n-i) (by omega) (by omega) h
        omega
    · exact hc
  · refine ⟨?_,?_,?_⟩
    · change x (d+1) = x (n-(d+1))
      rw [show n-(d+1)=d+1 by omega]
    · intro h
      have q := inject 1 (n-1) (by omega) (by omega) h
      omega
    · intro h
      have q := inject d (n-d) (by omega) (by omega) h
      omega

theorem mixedConditional {n : Nat} (c : ClosedSeq V B n)
    (girth : 16≤n) (even : n%2=0)
    (all : ∀ r d, r<936 → (d=7 ∨ d=8 ∨ d=9) → checkHalves r d=true) :
    65 ≤ cycleCharge chargeMix c := by
  by_cases large : 22 ≤ n
  · have h := sequenceChargeLower c chargeMix (fun a b d => chargeLower a.val b.val d.val)
    omega
  · obtain ⟨k,hk,hmin⟩ := leastIndex (fun i => (c.x i).val) n (by omega)
    let ct := c.rotate k hk
    have hr : ∀ i, 0<i → i<n → (ct.x 0).val < (ct.x i).val := by
      intro i hi hni
      have le := hmin (cutShift n k i) (cutShift_lt hk (by omega))
      have hz : (ct.x 0).val = (c.x k).val := by simp [ct,ClosedSeq.rotate,cutShift_zero hk]
      have l : (ct.x 0).val ≤ (ct.x i).val := by
        rw [hz]; exact le
      by_cases eq : (ct.x 0).val = (ct.x i).val
      · have fe := ct.injective 0 i (by omega) hni (Fin.ext eq)
        omega
      · omega
    rw [←rotateCharge c chargeMix hk]
    change 65 ≤ cycleCharge chargeMix ct
    have sz : n=16 ∨ n=18 ∨ n=20 := by omega
    rcases sz with rfl|rfl|rfl
    · rw [←splitCharge16 ct]
      exact halfPairCost ct (d:=7) (by decide) (by decide) hr (all _ _ (ct.x 0).isLt (by decide))
    · rw [←splitCharge18 ct]
      exact halfPairCost ct (d:=8) (by decide) (by decide) hr (all _ _ (ct.x 0).isLt (by decide))
    · rw [←splitCharge20 ct]
      exact halfPairCost ct (d:=9) (by decide) (by decide) hr (all _ _ (ct.x 0).isLt (by decide))

#print axioms mixedConditional
end F614040
