module
public import Mathlib.Probability.Independence.InfinitePi
public import Green17.RawPrefixHitting

public section
open MeasureTheory ProbabilityTheory Set
namespace Green17.PrefixHitting

variable {B : Type*} [MeasurableSpace B] (μ : Measure B) [IsProbabilityMeasure μ]

@[expose] def rawPrefix (n : ℕ) (x : ℕ → B) : Fin n → B := fun i => x i.val
@[expose] def rawTail (n : ℕ) (x : ℕ → B) : {i : ℕ // n ≤ i} → B := fun i => x i.val

theorem measurable_rawPrefix (n : ℕ) : Measurable (rawPrefix (B := B) n) :=
  Measurable.of_eval fun _ => measurable_pi_apply _
theorem measurable_rawTail (n : ℕ) : Measurable (rawTail (B := B) n) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

/-- The actual infinite raw word has the exact finite product prefix. -/
theorem infiniteRawPrefix_map (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => μ)).map (rawPrefix n) = Measure.pi (fun _ : Fin n => μ) := by
  have h := iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ b => b) (fun _ => measurable_id)
  have hi := iIndepFun.precomp (g := (Fin.val : Fin n → ℕ)) Fin.val_injective h
  have he := hi.map_fun_eq_pi_map (fun i => (measurable_pi_apply i.val).aemeasurable)
  change (Measure.infinitePi (fun _ : ℕ => μ)).map (fun (x : ℕ → B) (i : Fin n) => x i.val) = _
  simpa only [Measure.infinitePi_map_eval] using he

/-- All raw coordinates in the finite prefix are independent of the entire
remaining raw word, not just of finitely many later coordinates. -/
theorem infiniteRawPrefix_independent (n : ℕ) :
    IndepFun (rawPrefix n) (rawTail n) (Measure.infinitePi fun _ : ℕ => μ) := by
  let o := (inferInstance : MeasurableSpace (ℕ → B))
  let E (i : ℕ) := MeasurableSpace.comap (fun x : ℕ → B => x i) inferInstance
  have hE : ∀ i, E i ≤ o := fun i => (measurable_pi_apply i).comap_le
  have hind : iIndep E (Measure.infinitePi fun _ : ℕ => μ) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ b => b) (fun _ => measurable_id)
  have hd : Disjoint {i : ℕ | i < n} {i : ℕ | n ≤ i} := by
    rw [Set.disjoint_left]
    exact fun _ h₁ h₂ => (Nat.not_lt_of_le h₂) h₁
  have hin := indep_iSup_of_disjoint hE hind hd
  change Indep (MeasurableSpace.comap (rawPrefix (B := B) n) inferInstance)
    (MeasurableSpace.comap (rawTail (B := B) n) inferInstance) _
  rw [show MeasurableSpace.comap (rawPrefix (B := B) n) inferInstance = ⨆ i : Fin n, E i.val
      from MeasurableSpace.comap_process_pi _,
      show MeasurableSpace.comap (rawTail (B := B) n) inferInstance = ⨆ i : {i : ℕ // n ≤ i}, E i.val
      from MeasurableSpace.comap_process_pi _]
  apply indep_of_indep_of_le hin
  · exact iSup_le fun i => le_iSup_of_le i.val (le_iSup_of_le i.isLt le_rfl)
  · exact iSup_le fun i => le_iSup_of_le i.val (le_iSup_of_le i.property le_rfl)

@[expose] def rawJoin (n : ℕ) (z : (Fin n → B) × ({i : ℕ // n ≤ i} → B)) (i : ℕ) : B :=
  if h : i < n then z.1 ⟨i,h⟩ else z.2 ⟨i, Nat.le_of_not_gt h⟩

theorem measurable_rawJoin (n : ℕ) : Measurable (rawJoin (B := B) n) := by
  apply Measurable.of_eval
  intro i
  by_cases h : i < n
  · simpa only [rawJoin,dite_eq_left h,Function.comp_def] using
      (measurable_pi_apply (⟨i,h⟩ : Fin n)).comp measurable_fst
  · simpa only [rawJoin,dite_eq_right h,Function.comp_def] using
      (measurable_pi_apply (⟨i,Nat.le_of_not_gt h⟩ : {i : ℕ // n ≤ i})).comp measurable_snd

theorem rawJoin_recovers (n : ℕ) (x : ℕ → B) :
    rawJoin n (rawPrefix n x,rawTail n x) = x := by
  funext i
  unfold rawJoin
  split <;> rfl

#print axioms rawJoin_recovers
#print axioms infiniteRawPrefix_map
#print axioms infiniteRawPrefix_independent
end Green17.PrefixHitting
