module
public import Green17.GlobalComplementForms
public import Green17.AmbientSingletonExpression

public section
open Filter MeasureTheory Matrix WithLp
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct

variable (N : ℕ → ℕ) (hN : ∀ i, 0 < N i) (U : Ultrafilter ℕ)
variable (F : ∀ m, ℕ → PrimitiveFiniteForm U (LocalComplementSpace N m))
local notation "D" => (globalPhysicalDegree (fun _ : ℕ => ℕ) (fun m =>
  catalogueDegrees U (FullRoleSpace N) (fun j => physicalPadForm N U m (F m j))))
local notation "A" => (globalPhysicalFamily N hN (fun _ : ℕ => ℕ) (fun m =>
  catalogueDegrees U (FullRoleSpace N) (fun j => physicalPadForm N U m (F m j))) (fun m =>
  catalogueFamilies U (FullRoleSpace N) (fun j => physicalPadForm N U m (F m j))))
local notation "S" => (fun i => Fin (N i))
local notation "GD" => (ternaryMixedRoleDegree D)
local notation "GA" => (ternaryMixedRoleCatalogue S D A)

@[expose] def globalPhysicalRawNum (p : (ℕ × Fin 2) × Fin 3) : ℕ :=
  ternaryMixedRoleLabel (Sum.inl p.1 : GlobalPhysicalLabel (fun _ => ℕ)) p.2

theorem ambientSingletonExpression_physical_transport {I : Type*} (B : I → Type*)
    [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    (d : ℕ → ℕ) (a : ∀ n, GradeFamilies B (d n)) (k e : ℕ) (h : d k = e)
    (c : GradeFamilies B e) (hc : transportGradeFamilies B h (a k) = c) (i : I) :
    (ambientSingletonExpression k).physical B d a i = chaosL2 (c.val i).val.ofLp := by
  subst e
  rw [← hc,ambientSingletonExpression_physical]
  rfl

theorem globalPhysicalRawExpression_physical
    (p : (ℕ × Fin 2) × Fin 3) (i : ℕ) :
    (ambientSingletonExpression (globalPhysicalRawNum p)).physical (FullAtomSpace N) GD GA i =
      roleGaussianPullback (ternaryRoleSite (Fin (N i)) p.2) (ternaryRoleSite_isometry p.2)
        (chaosL2 ((gradeOneCoordinate (globalPhysicalSite N hN p.1.1 i,p.1.2)).val.ofLp)) := by
  let k : GlobalPhysicalLabel (fun _ => ℕ) := Sum.inl p.1
  have hD : GD (globalPhysicalRawNum p) = 1 :=
    dependentCatalogueDegrees_encode (D ∘ Prod.fst) (k,p.2)
  have hA := dependentCatalogueFamily_encode (FullAtomSpace N) (D ∘ Prod.fst)
    (ternaryMixedRoleFamily S D A) (k,p.2)
  let a := ternaryRoleImage S p.2 (physicalRawPrimitive S (globalPhysicalSite N hN p.1.1) p.1.2)
  have hA' : transportGradeFamilies (FullAtomSpace N) hD (GA (globalPhysicalRawNum p)) = a := hA
  rw [ambientSingletonExpression_physical_transport (FullAtomSpace N) GD GA _ 1 hD a hA',
    roleGaussianPullback_chaosL2]
  rfl

#print axioms globalPhysicalRawExpression_physical
end Green17.PhaseHaar
