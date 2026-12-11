module
public import Green17.PhaseRawGaussianTerminal

public section
open MeasureTheory ProbabilityTheory Filter Set
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.PrefixHitting

variable {K : Type} [Encodable K]
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ)
variable (D : K → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
variable (R : RoleProjectionData S U D A (originalWindowGenerators S U D A) originalWindowSizes)
local notation "V" => originalWindowGenerators S U D A
local notation "W" => originalWindowSizes

variable {G B L : Type*} [AddCommGroup G] [Countable G] [AddCommGroup B]
variable (F : G →+ (L → B)) (P : Set (Fin 3 → L))

@[expose] noncomputable def productTerminalJointHead (C : GaussianHeadCoefficients S U D A V W R)
    (X : Fin 3 → (ℕ → ℝ) → GaussianTerm S U D A R C) (n : ℕ) (x : ProductTerminalJoint F P)
    (j : Fin 3) : ProductTerminalHead S U D A R (G := G) n :=
  productTerminalHead S U D A R C n (productTerminalRole S U D A R F P C X j x)

theorem productTerminalJointHead_transition (C : GaussianHeadCoefficients S U D A V W R)
    (X : Fin 3 → (ℕ → ℝ) → GaussianTerm S U D A R C) (n l : ℕ) (h : n ≤ l) :
    productTerminalJointHead S U D A R F P C X n =
      (fun f j => productTerminalTransition S U D A R (G := G) C n l h (f j)) ∘
      productTerminalJointHead S U D A R F P C X l := by
  funext x j
  exact congrFun (productTerminalHead_transition S U D A R (G := G) C n l h)
    (productTerminalRole S U D A R F P C X j x)

theorem productTerminalJointHead_indep (C : GaussianHeadCoefficients S U D A V W R)
    (X : Fin 3 → (ℕ → ℝ) → GaussianTerm S U D A R C) (hXm : ∀ j, Measurable (X j))
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : RoleProjectedMarginals S U D A V W R ν)
    (hX : ∀ j, (Subtype.val ∘ X j) =ᵐ[(ν : Measure (ℕ → ℝ))] gaussianHeadPath S U D A V W R j)
    (hU : (U : Filter ℕ) ≤ atTop) (hD : ∀ k, 0 < D k) (n : ℕ) (j : Fin 3) :
    IndepFun (productTerminalJointHead S U D A R F P C X n)
      (productTerminalTail S U D A R C hD n ∘ productTerminalRole S U D A R F P C X j)
      (productTerminalJointLaw F P ν) := by
  let p (φ : PhaseJoint F P) (j : Fin 3) := phaseRole F P j φ
  let g (x : ℕ → ℝ) (j : Fin 3) := (X j x).val n
  let t := gaussianTerminalTail S U D A R C hD n ∘ X j
  let raw (x : {i : ℕ // n ≤ i} → ternaryPhaseSupport) (i : {i : ℕ // n ≤ i}) := rawRole j (x i)
  have hp : Measurable p := Measurable.of_eval fun _ => (continuous_pullbackPhase _ _ _ _).measurable
  have hg : Measurable g := Measurable.of_eval fun j =>
    (measurable_compatibleHead (gaussianHeadTransition S U D A V W R C) n).comp (hXm j)
  have ht : Measurable t := (measurable_gaussianTerminalTail S U D A R C hD n).comp (hXm j)
  have hr : Measurable raw := Measurable.of_eval fun i => (measurable_rawRole j).comp (measurable_pi_apply i)
  have ha := indepFun_product_heads_tails (phaseHaar (phaseResonance F P)) (ν : Measure (ℕ → ℝ))
    p (fun _ => ()) g t hp measurable_const hg ht (indepFun_const_right p ())
    (gaussianTerminal_jointHead_independent S U D A R C hD hU ν hν X hX n j)
  have ha' := ha.comp measurable_id measurable_snd
  have hb := (infiniteRawPrefix_independent (ternaryPhaseProbability : Measure ternaryPhaseSupport) n).comp
    measurable_id hr
  let e (z : ((Fin 3 → PhaseMargin (G := G)) ×
      (Fin 3 → RoleProjectedHead S U D A V W R n → ℝ)) × (Fin n → ternaryPhaseSupport))
      (l : Fin 3) : ProductTerminalHead S U D A R (G := G) n :=
    ((z.1.1 l,z.1.2 l),fun i => rawRole l (z.2 i))
  have he : Measurable e := by
    apply Measurable.of_eval
    intro l
    refine (((measurable_pi_apply l).comp (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_pi_apply l).comp (measurable_snd.comp measurable_fst))).prodMk ?_
    exact Measurable.of_eval fun i => (measurable_rawRole l).comp ((measurable_pi_apply i).comp measurable_snd)
  have h := indepFun_product_heads_tails
    ((phaseHaar (phaseResonance F P)).prod (ν : Measure (ℕ → ℝ))) rawJointWordLaw
    (fun z => (p z.1,g z.2)) (fun z => t z.2)
    (rawPrefix n) (raw ∘ rawTail n)
    ((hp.comp measurable_fst).prodMk (hg.comp measurable_snd)) (ht.comp measurable_snd)
    (measurable_rawPrefix n) (hr.comp (measurable_rawTail n)) ha' hb
  exact h.comp he measurable_id

#print axioms productTerminalJointHead_indep
end Green17.PhaseHaar
