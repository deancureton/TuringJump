module

public import TuringJump.Coding.ArithmeticCohen.ForcingDecision
public import TuringJump.Coding.Binary.ComputableDense

/-! Truth for the original oracle arithmetic on actual arithmetic Cohen generics. -/

@[expose] public section
namespace TuringJump.Coding.ArithmeticCohen
open OracleArithmetic Forcing

private theorem prefix_le_prefix (G : Set ℕ) {i j : ℕ} (h : i ≤ j) :
    realPrefix (setReal G) i <+: realPrefix (setReal G) j :=
  (realPrefix_initialSegment _ i).prefix_realPrefix (by simpa using h)

private theorem finiteAtomForces_sound (A G : Set ℕ) {α : Type} [Fintype α]
    (t u : ProgramTerm α) (v : α → ℕ) (k : ℕ)
    (h : FiniteAtomForces A t u v (realPrefix (setReal G) k)) :
    t.eval (PrimitiveCode.eval (characteristic (setJoin A G))) (characteristic (setJoin A G)) v =
      u.eval (PrimitiveCode.eval (characteristic (setJoin A G))) (characteristic (setJoin A G)) v := by
  have ht := atomForces_sound A G (t.rename (Fintype.equivFin α))
    (u.rename (Fintype.equivFin α)) (v ∘ (Fintype.equivFin α).symm)
    (realPrefix_initialSegment _ k) h
  simpa only [Term.eval_rename,Function.comp_def,Equiv.symm_apply_apply] using ht

private theorem exists_finiteAtomForces_prefix (A G : Set ℕ) {α : Type} [Fintype α]
    (t u : ProgramTerm α) (v : α → ℕ)
    (h : t.eval (PrimitiveCode.eval (characteristic (setJoin A G))) (characteristic (setJoin A G)) v =
      u.eval (PrimitiveCode.eval (characteristic (setJoin A G))) (characteristic (setJoin A G)) v) :
    ∃ k, FiniteAtomForces A t u v (realPrefix (setReal G) k) := by
  have ht : (t.rename (Fintype.equivFin α)).eval
      (PrimitiveCode.eval (characteristic (setJoin A G))) (characteristic (setJoin A G))
      (v ∘ (Fintype.equivFin α).symm) =
      (u.rename (Fintype.equivFin α)).eval
      (PrimitiveCode.eval (characteristic (setJoin A G))) (characteristic (setJoin A G))
      (v ∘ (Fintype.equivFin α).symm) := by
    simpa only [Term.eval_rename,Function.comp_def,Equiv.symm_apply_apply] using h
  obtain ⟨k,_,hk⟩ := exists_atomForces_prefix A G _ _ _ ht 0
  exact ⟨k,hk⟩

private theorem truth_of_meets_requirements (A G : Set ℕ)
    (hImp : ∀ (α : Type) [Fintype α] (φ ψ : ProgramFormula α) (v : α → ℕ),
      BinaryGeneric.Meets G (implicationRequirement A φ ψ v))
    (hAll : ∀ (α : Type) [Fintype α] (φ : ProgramFormula (Option α)) (v : α → ℕ),
      BinaryGeneric.Meets G (universalRequirement A φ v))
    {α : Type} (φ : ProgramFormula α) : ∀ [Fintype α] (v : α → ℕ),
    φ.eval (PrimitiveCode.eval (characteristic (setJoin A G))) (characteristic (setJoin A G)) v ↔
      ∃ k, Forces A φ v (realPrefix (setReal G) k) := by
  induction φ with
  | equal t u =>
    intro inst v
    exact ⟨exists_finiteAtomForces_prefix A G t u v,
      fun ⟨k,hk⟩ => finiteAtomForces_sound A G t u v k hk⟩
  | falsum => intro inst v; simp [Formula.eval,Forces]
  | imp φ ψ hφ hψ =>
    intro inst v
    constructor
    · intro h
      obtain ⟨k,hk⟩ := hImp _ φ ψ v
      rcases hk with hk | ⟨hf,hn⟩
      · exact ⟨k,hk⟩
      · have hψtrue := h ((hφ v).mpr ⟨k,hf⟩)
        obtain ⟨n,hn'⟩ := (hψ v).mp hψtrue
        exact (hn (realPrefix (setReal G) (max k n))
          (prefix_le_prefix G (le_max_left _ _))
          (forces_mono A ψ v (prefix_le_prefix G (le_max_right _ _)) hn')).elim
    · rintro ⟨k,hk⟩ h
      obtain ⟨n,hn⟩ := (hφ v).mp h
      apply (hψ v).mpr
      exact ⟨max k n,hk _ (prefix_le_prefix G (le_max_left _ _))
        (forces_mono A φ v (prefix_le_prefix G (le_max_right _ _)) hn)⟩
  | all φ ih =>
    intro inst v
    constructor
    · intro h
      obtain ⟨k,hk⟩ := hAll _ φ v
      rcases hk with hk | ⟨n,hn⟩
      · exact ⟨k,hk⟩
      · obtain ⟨l,hl⟩ := (ih (Formula.extend n v)).mp (h n)
        exact (hn (realPrefix (setReal G) (max k l))
          (prefix_le_prefix G (le_max_left _ _))
          (forces_mono A φ (Formula.extend n v) (prefix_le_prefix G (le_max_right _ _)) hl)).elim
    · rintro ⟨k,hk⟩ n
      exact (ih (Formula.extend n v)).mpr ⟨k,hk n⟩

private theorem arithmeticGeneric_meets_decidable (A G : Set ℕ)
    (hG : ArithmeticallyCohenGeneric A G) (D : Set (List Bool))
    (hdense : BinaryGeneric.Dense D)
    (hD : ∃ r, ∃ d : ℕ → Bool, ComputableIn {oracle (jumpOracle r A)} d ∧
      ∀ k, d k = true ↔ (decodeList (α := Bool)) k ∈ D) :
    BinaryGeneric.Meets G D := by
  classical
  obtain ⟨r,d,hd,he⟩ := hD
  have hw := computableIn_comp_general hd (Primrec.encode (α := List Bool)).computableIn
  have hw' : ComputableIn {oracle (jumpOracle r A)} (fun w : List Bool => decide (w ∈ D)) := by
    apply hw.of_eq
    intro w
    apply congrArg Part.some
    apply Bool.eq_iff_iff.mpr
    simpa only [decodeList,Encodable.encodek,Option.getD_some,
      decide_eq_true_eq] using he (Encodable.encode w)
  exact BinaryGeneric.CohenGeneric.meets_computable_dense (hG r) D hdense hw'

/-- Actual arithmetic Cohen genericity discharges every logical requirement. The oracle is exactly
the original join A ⊕ G throughout. -/
theorem eval_iff_exists_forces_prefix (A G : Set ℕ)
    (hG : ArithmeticallyCohenGeneric A G) {α : Type} [Fintype α]
    (φ : ProgramFormula α) (v : α → ℕ) :
    φ.eval (PrimitiveCode.eval (characteristic (setJoin A G))) (characteristic (setJoin A G)) v ↔
      ∃ k, Forces A φ v (realPrefix (setReal G) k) := by
  apply truth_of_meets_requirements A G
  · intro β hβ ψ χ w
    exact arithmeticGeneric_meets_decidable A G hG (implicationRequirement A ψ χ w)
      (implicationRequirement_dense A ψ χ w) (exists_implicationRequirement_decider A ψ χ w)
  · intro β hβ ψ w
    exact arithmeticGeneric_meets_decidable A G hG (universalRequirement A ψ w)
      (universalRequirement_dense A ψ w) (exists_universalRequirement_decider A ψ w)

/-- The truth lemma on actual original finite-word initial segments. -/
theorem eval_iff_exists_initialSegment_forces (A G : Set ℕ)
    (hG : ArithmeticallyCohenGeneric A G) {α : Type} [Fintype α]
    (φ : ProgramFormula α) (v : α → ℕ) :
    φ.eval (PrimitiveCode.eval (characteristic (setJoin A G))) (characteristic (setJoin A G)) v ↔
      ∃ σ : List Bool, InitialSegment σ (setReal G) ∧ Forces A φ v σ := by
  rw [eval_iff_exists_forces_prefix A G hG φ v]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨realPrefix (setReal G) k,realPrefix_initialSegment _ k,hk⟩
  · rintro ⟨σ,hσ,hf⟩
    have he : realPrefix (setReal G) σ.length = σ := by
      apply List.ext_getElem
      · simp
      · intro i hi hj
        simpa [realPrefix] using (hσ i hj).symm
    exact ⟨σ.length,he.symm ▸ hf⟩

/-- Forcing at any original generic prefix implies actual arithmetic truth. -/
theorem forces_sound_on_arithmeticGeneric (A G : Set ℕ)
    (hG : ArithmeticallyCohenGeneric A G) {α : Type} [Fintype α]
    (φ : ProgramFormula α) (v : α → ℕ) {σ : List Bool}
    (hσ : InitialSegment σ (setReal G)) (hf : Forces A φ v σ) :
    φ.eval (PrimitiveCode.eval (characteristic (setJoin A G))) (characteristic (setJoin A G)) v :=
  (eval_iff_exists_initialSegment_forces A G hG φ v).mpr ⟨σ,hσ,hf⟩

end TuringJump.Coding.ArithmeticCohen
