import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Finite
import MixedWitness

namespace EG64

def closedFromMixIsCycle {A : Type} {G : SimpleGraph A} {u : A}
    (p : G.Walk u u) (hp : p.IsCycle) : ClosedSeq A G.Adj p.length :=
  ⟨p.getVert, hp.three_le_length, p.getVert_length.trans p.getVert_zero.symm,
    fun i j hi hj he => hp.getVert_injOn' (by change i ≤ p.length-1; omega)
      (by change j ≤ p.length-1; omega) he,
    fun _ h => p.adj_getVert_succ h⟩

open scoped Classical in
theorem exists_cubic_mathlib_of_powers {N : Nat}
    (R : Fin N → Fin N → Prop)
    (hsym : ∀ a b, R a b → R b a) (hirr : ∀ a, ¬ R a a)
    (hdeg : CubicOn R) (hpow : PowersThrough64 R) :
    ∃ G : SimpleGraph (Fin N), G.IsRegularOfDegree 3 ∧
      (∀ u (p : G.Walk u u), p.IsCycle → ∀ k, 2 ≤ k → k ≤ 6 → p.length ≠ 2^k) := by
  let G : SimpleGraph (Fin N) := ⟨R, ⟨hsym⟩, ⟨hirr⟩⟩
  refine ⟨G, ?_, ?_⟩
  · intro v
    obtain ⟨a,b,c,hab,hac,hbc,H⟩ := hdeg v
    have h : G.neighborFinset v = {a,b,c} := by
      ext w
      rw [SimpleGraph.mem_neighborFinset]
      change R v w ↔ w ∈ ({a,b,c} : Finset (Fin N))
      simpa only [Finset.mem_insert, Finset.mem_singleton] using H w
    rw [← SimpleGraph.card_neighborFinset_eq_degree, h]
    simp [hab,hac,hbc]
  · intro u p hp k lo hi eq
    apply hpow k lo hi
    rw [←eq]
    exact ⟨closedFromMixIsCycle p hp⟩

#print axioms exists_cubic_mathlib_of_powers
end EG64
