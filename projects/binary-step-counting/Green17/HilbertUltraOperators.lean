module
public import Green17.HilbertUltraproduct
public import Mathlib.Topology.Algebra.LinearMapCompletion

/-! Uniformly bounded coordinatewise operators act on the completed Hilbert
ultraproduct. Their action and pairings are exact on represented vectors. -/
public section
open Filter
open scoped Topology InnerProductSpace
namespace Green17.HilbertUltra

variable {I : Type*} (E F : I → Type*)
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
variable [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
variable (U : Ultrafilter I) (T : ∀ i, E i →L[ℝ] F i) (C : ℝ) (hC : ∀ i, ‖T i‖ ≤ C)

@[expose] noncomputable def mapFamily : boundedFamilies E →ₗ[ℝ] boundedFamilies F where
  toFun x := ⟨fun i => T i (x.val i),by
    obtain ⟨R,hR⟩ := x.property
    refine ⟨C * max R 0,fun i => ?_⟩
    apply ((T i).le_opNorm _).trans
    exact mul_le_mul (hC i) ((hR i).trans (le_max_left _ _)) (norm_nonneg _)
      ((norm_nonneg _).trans (hC i))⟩
  map_add' x y := by ext i; exact map_add (T i) _ _
  map_smul' c x := by ext i; exact map_smul (T i) _ _

theorem norm_familyClass_map_le (x : boundedFamilies E) :
    ‖familyClass F U (mapFamily E F T C hC x)‖ ≤ C * ‖familyClass E U x‖ := by
  apply le_of_tendsto_of_tendsto (tendsto_norm_familyClass F U _)
    ((tendsto_const_nhds (x := C)).mul (tendsto_norm_familyClass E U x))
  refine Eventually.of_forall fun i => ?_
  change ‖T i (x.val i)‖ ≤ C * ‖x.val i‖
  exact ((T i).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC i) (norm_nonneg _))

@[simp] theorem norm_familyClass_eq_pre (x : boundedFamilies E) :
    ‖familyClass E U x‖ = ‖fromFamily E U x‖ := by
  change ‖((SeparationQuotient.mk (fromFamily E U x) :
      SeparationQuotient (PreUltra E U)) : HilbertLimit E U)‖ = _
  simp

@[expose] noncomputable def preOperator : PreUltra E U →L[ℝ] PreUltra F U :=
  ((fromFamily F U).comp ((mapFamily E F T C hC).comp
    (show PreUltra E U →ₗ[ℝ] boundedFamilies E from LinearMap.id))).mkContinuous C <|
    fun x => by
      let y : boundedFamilies E := x
      change ‖fromFamily F U (mapFamily E F T C hC y)‖ ≤ C * ‖fromFamily E U y‖
      rw [← norm_familyClass_eq_pre F U,← norm_familyClass_eq_pre E U]
      exact norm_familyClass_map_le E F U T C hC y

@[expose] noncomputable def separatedOperator :
    SeparationQuotient (PreUltra E U) →L[ℝ] SeparationQuotient (PreUltra F U) :=
  SeparationQuotient.liftCLM
    ((SeparationQuotient.mkCLM ℝ (PreUltra F U)).comp (preOperator E F U T C hC))
    (fun _ _ h => (h.map (by fun_prop)).eq)

@[expose] noncomputable def limitOperator : HilbertLimit E U →L[ℝ] HilbertLimit F U :=
  (separatedOperator E F U T C hC).completion

theorem limitOperator_familyClass (x : boundedFamilies E) :
    limitOperator E F U T C hC (familyClass E U x) =
      familyClass F U (mapFamily E F T C hC x) := by
  unfold limitOperator familyClass
  rw [ContinuousLinearMap.completion_apply_coe]
  rfl

theorem tendsto_inner_limitOperator (x : boundedFamilies E) (y : boundedFamilies F) :
    Tendsto (fun i => ⟪T i (x.val i), y.val i⟫_ℝ) (U : Filter I)
      (𝓝 ⟪limitOperator E F U T C hC (familyClass E U x), familyClass F U y⟫_ℝ) := by
  rw [limitOperator_familyClass]
  exact tendsto_inner_familyClass F U _ y

#print axioms limitOperator_familyClass
#print axioms tendsto_inner_limitOperator
end Green17.HilbertUltra
