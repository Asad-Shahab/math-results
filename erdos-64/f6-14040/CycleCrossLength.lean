import CycleRotate
import CycleBudget

namespace EG64

theorem sum_pos_of_mem {xs : List Nat} {a : Nat} (h : a ∈ xs) (ha : 0 < a) :
    0 < xs.sum := by
  induction xs with
  | nil => simp at h
  | cons b bs ih =>
    simp only [List.mem_cons] at h
    simp only [List.sum_cons]
    cases h with
    | inl hb => omega
    | inr hb => have := ih hb; omega

/-- A general crossing-cycle exclusion: an expanded simple cycle that
leaves one fiber has length strictly greater than four times the base
girth, whenever every base cycle at the girth bound escapes at one port. -/
theorem crossCycle_longer_than_four_girth
    {A V : Type} {R : A → A → Prop} {B : V → V → Prop} {n g : Nat}
    (c : ClosedSeq A R n) (f : A → V) (D : A → A → Nat) (u : V → V)
    (hex : ∃ i, i < n ∧ f (c.x i) ≠ f (c.x (i+1)))
    (hdegree : AtMostThree B) (hsymm : ∀ {a b}, B a b → B b a)
    (hirr : ∀ a, ¬ B a a)
    (hbase : ∀ {a b}, R a b → f a ≠ f b → B (f a) (f b))
    (hunique : ∀ {a b z w}, R a b → R z w → f a ≠ f b →
      SameEdge (f a) (f b) (f z) (f w) → SameEdge a b z w)
    (hgirth : ∀ {m}, ClosedSeq V B m → g ≤ m)
    (hescape : ∀ {m} (v : Fin m → V), m = g →
      (∀ i j, v i = v j → i = j) →
      (∀ i, B (v i) (v (nextFin i))) →
      ∃ i, u (v i) ≠ v (prevFin i) ∧ u (v i) ≠ v (nextFin i))
    (hzero : ∀ a, D a a = 0)
    (hstep : ∀ {a b d}, f a = f b → f b = f d → R b d → D a d ≤ D a b + 1)
    (hports : ∀ {a b d e : A}, R a b → R d e → f a ≠ f b → f d ≠ f e →
      f b = f d → f a ≠ f e →
      3+2*escapeIndicator u (f a) (f b) (f e) ≤ D b d) :
    4*g < n := by
  obtain ⟨k,hk,hcross⟩ := hex
  let d := c.rotate (cycNext n k) (cycNext_lt (by omega))
  have hcut : f (d.x (n-1)) ≠ f (d.x n) := c.rotate_cut f hk hcross
  obtain ⟨p⟩ := project_cutCycle d f hcut hdegree (fun {_ _} => hsymm) hirr
    (fun {_ _} => hbase) (fun {_ _ _ _} => hunique)
  have hm := hgirth (p.toBase)
  let vnat := fun j => f (d.x (p.seg.pos j))
  let e := fun j => escapeIndicator u (vnat (cycPrev p.seg.m j)) (vnat j)
    (vnat (cycNext p.seg.m j))
  have budget : 4*p.seg.m+2*((List.range p.seg.m).map e).sum ≤ n :=
    p.lengthBudget d f D u hzero (fun {_ _ _} => hstep) (fun {_ _ _ _} => hports)
  by_cases h : p.seg.m = g
  · obtain ⟨i,hi⟩ := hescape (fun j => vnat j.val) h p.injective p.adjacent
    have eh : e i.val = 1 := by
      unfold e
      change escapeIndicator u (vnat (prevFin i).val) (vnat i.val) (vnat (nextFin i).val) = 1
      rw [escapeIndicator,ite_eq_left hi]
    have hmem : e i.val ∈ (List.range p.seg.m).map e :=
      List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩
    have hp := sum_pos_of_mem hmem (by rw [eh]; omega)
    omega
  · omega

#print axioms project_cutCycle
#print axioms Projection.lengthBudget
#print axioms crossCycle_longer_than_four_girth

end EG64
