module
public import Green17.GlobalPhysicalCatalogue
public import Green17.RawResidualProjection

public section
open Filter WithLp
open scoped Topology InnerProductSpace
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.HilbertUltra

variable (N : ℕ → ℕ) (hN : ∀ i, 0 < N i) (U : Ultrafilter ℕ)

@[expose] noncomputable def globalPhysicalRawVector (p : ℕ × Fin 2) :
    GradeLimit (fun i => Fin (N i) × Fin 2) U 1 :=
  gradeClass _ U 1 (physicalRawPrimitive (fun i => Fin (N i))
    (globalPhysicalSite N hN p.1) p.2)

theorem globalPhysicalRawVector_orthonormal (hGrow : Tendsto N (U : Filter ℕ) atTop) :
    Orthonormal ℝ (globalPhysicalRawVector N hN U) := by
  classical
  rw [orthonormal_iff_ite]
  intro p q
  let fp := physicalRawPrimitive (fun i => Fin (N i)) (globalPhysicalSite N hN p.1) p.2
  let fq := physicalRawPrimitive (fun i => Fin (N i)) (globalPhysicalSite N hN q.1) q.2
  have hl := tendsto_inner_familyClass _ U fp fq
  have he : (fun i => inner ℝ (fp.val i) (fq.val i)) =ᶠ[(U : Filter ℕ)]
      fun _ => if p = q then (1:ℝ) else 0 := by
    filter_upwards [(tendsto_atTop.1 hGrow) (max p.1 q.1 + 1)] with i hi
    have hp : p.1 < N i := (Nat.lt_succ_of_le (le_max_left _ _)).trans_le hi
    have hq : q.1 < N i := (Nat.lt_succ_of_le (le_max_right _ _)).trans_le hi
    let a := (globalPhysicalSite N hN p.1 i,p.2)
    let b := (globalPhysicalSite N hN q.1 i,q.2)
    have hc : (fun _ : Fin 1 => a) = (fun _ => b) ↔ p = q := by
      constructor
      · intro H
        have H' := congrFun H 0
        apply Prod.ext
        · have H'' := congrArg (fun z : Fin (N i) × Fin 2 => z.1.val) H'
          simpa only [a,b,globalPhysicalSite,dite_eq_left hp,dite_eq_left hq] using H''
        · exact congrArg (fun z : Fin (N i) × Fin 2 => z.2) H'
      · intro h; subst q; rfl
    change ⟪EuclideanSpace.single (fun _ : Fin 1 => a) (1:ℝ),
      EuclideanSpace.single (fun _ : Fin 1 => b) (1:ℝ)⟫_ℝ = _
    rw [EuclideanSpace.inner_single_left]
    simp only [map_one,one_mul,PiLp.single_apply,hc]
  exact tendsto_nhds_unique (hl.congr' he) tendsto_const_nhds

#print axioms globalPhysicalRawVector_orthonormal
end Green17.PhaseHaar
