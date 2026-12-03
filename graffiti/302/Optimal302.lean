import Factor302
import Graffiti302Even

namespace Optimal302
open SimpleGraph Finset Factor302

private theorem even_count_eq {V : Type*} [Fintype V] (G : SimpleGraph V) (r : V) :
    (Graffiti302Even.evenVertices G r).card = Factor302.evenCount G r := by
  classical
  unfold Factor302.evenCount
  congr 1

/-- Universal upper bound in exactly the same definitions as Factor302's sharp family. -/
theorem gamma_le_two_even {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hn : 2 < Fintype.card V) (hg : G.Connected) :
    gammaT G ≤ 2 * minEven G := by
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  change gammaT G ≤ 2 * sInf (Set.range (Factor302.evenCount G))
  obtain ⟨r,hr⟩ := Nat.sInf_mem (Set.range_nonempty (Factor302.evenCount G))
  obtain ⟨D,hD,hc⟩ := Graffiti302Even.root_even_witness hg r
  rw [even_count_eq,hr] at hc
  have hmem : D.card ∈ {k | ∃ U : Finset V, Total G U ∧ U.card = k} := ⟨D,hD,rfl⟩
  exact (Nat.sInf_le hmem).trans hc

theorem sharp_frequency_one (c : ℝ) (hc : c < 2) :
    ∃ m : ℕ, 3 ≤ m ∧ (family m).Connected ∧ frequency (family m)ᶜ = 1 ∧
      c * ((minEven (family m) : ℝ) + frequency (family m)ᶜ) < gammaT (family m) := by
  obtain ⟨m,hm,hc',bad,_⟩ := Factor302.sharp c hc
  exact ⟨m,hm,hc',Factor302.frequency_eq hm,bad⟩

/-- Complete characterization of universal multiplicative constants in the repaired #302. -/
theorem two_term_multiplier_iff (c : ℝ) :
    (∀ (V : Type) [Fintype V] (G : SimpleGraph V), 2 < Fintype.card V → G.Connected →
      (gammaT G : ℝ) ≤ c * ((minEven G : ℝ) + frequency Gᶜ)) ↔ 2 ≤ c := by
  constructor
  · exact Factor302.necessary c
  · intro hc V _ G hn hg
    have h : (gammaT G : ℝ) ≤ 2 * (minEven G : ℝ) := by
      exact_mod_cast gamma_le_two_even G hn hg
    have hf : (0 : ℝ) ≤ frequency Gᶜ := Nat.cast_nonneg _
    have he : (0 : ℝ) ≤ minEven G := Nat.cast_nonneg _
    exact (show (gammaT G : ℝ) ≤ 2 * ((minEven G : ℝ) + frequency Gᶜ) by linarith).trans
      (mul_le_mul_of_nonneg_right hc (add_nonneg he hf))

/-- Complete characterization for the even-distance denominator alone. -/
theorem even_only_multiplier_iff (c : ℝ) :
    (∀ (V : Type) [Fintype V] (G : SimpleGraph V), 2 < Fintype.card V → G.Connected →
      (gammaT G : ℝ) ≤ c * (minEven G : ℝ)) ↔ 2 ≤ c := by
  constructor
  · intro h
    by_contra! hc
    obtain ⟨m,hm,conn,_,bad⟩ := Factor302.sharp c hc
    exact (not_lt_of_ge (h (Factor302.V m) (family m) (by rw [Factor302.order]; omega) conn)) bad
  · intro hc V _ G hn hg
    have h : (gammaT G : ℝ) ≤ 2 * (minEven G : ℝ) := by
      exact_mod_cast gamma_le_two_even G hn hg
    exact h.trans (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))

#print axioms gamma_le_two_even
#print axioms sharp_frequency_one
#print axioms two_term_multiplier_iff
#print axioms even_only_multiplier_iff
end Optimal302
