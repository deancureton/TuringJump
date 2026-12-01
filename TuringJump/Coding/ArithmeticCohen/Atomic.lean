module

public import TuringJump.Coding.ArithmeticCohen.Certificates
public import TuringJump.Coding.OracleArithmetic.TermPrograms

/-! Effective Cohen forcing for equality of the original arithmetic program terms.
All computation, totality and continuity come from the actual term compiler. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Coding.ArithmeticCohen
open OracleArithmetic


/-- An original atom is forced if no stronger finite word admits an actual
negative computation certificate. -/
def AtomForces (A : Set ℕ) {n : ℕ} (t u : ProgramTerm (Fin n))
    (v : Fin n → ℕ) (σ : List Bool) : Prop :=
  ProgramForces A (termCode t) (termCode u) (codeValuation v) σ

/-- Exact total evaluation at every original oracle, including every completion. -/
theorem termCode_returns (D : Set ℕ) {n : ℕ} (t : ProgramTerm (Fin n)) (v : Fin n → ℕ) :
    t.eval (PrimitiveCode.eval (characteristic D)) (characteristic D) v ∈
      (termCode t).eval (oracle D) (codeValuation v) := by
  rw [show oracle D = (fun k => Part.some (characteristic D k)) from rfl,
    eval_termCode]
  simp

/-- Forcing equality is sound for every original completion, without genericity. -/
theorem atomForces_sound (A G : Set ℕ) {n : ℕ} (t u : ProgramTerm (Fin n))
    (v : Fin n → ℕ) {σ : List Bool} (hσ : Forcing.InitialSegment σ (setReal G))
    (hf : AtomForces A t u v σ) :
    t.eval (PrimitiveCode.eval (characteristic (setJoin A G))) (characteristic (setJoin A G)) v =
    u.eval (PrimitiveCode.eval (characteristic (setJoin A G))) (characteristic (setJoin A G)) v :=
  programForces_sound A G _ _ hσ hf (termCode_returns _ t v) (termCode_returns _ u v)

/-- Every true original equality has an actual forcing prefix, arbitrarily long. -/
theorem exists_atomForces_prefix (A G : Set ℕ) {n : ℕ} (t u : ProgramTerm (Fin n))
    (v : Fin n → ℕ)
    (h : t.eval (PrimitiveCode.eval (characteristic (setJoin A G))) (characteristic (setJoin A G)) v =
      u.eval (PrimitiveCode.eval (characteristic (setJoin A G))) (characteristic (setJoin A G)) v)
    (bound : ℕ) :
    ∃ k, bound ≤ k ∧ AtomForces A t u v (Forcing.realPrefix (setReal G) k) := by
  apply exists_programForces_prefix A G _ _ (termCode_returns _ t v) _ bound
  rw [h]
  exact termCode_returns _ u v


theorem atomForces_mono (A : Set ℕ) {n : ℕ} (t u : ProgramTerm (Fin n))
    (v : Fin n → ℕ) {σ τ : List Bool} (h : σ <+: τ) (hf : AtomForces A t u v σ) :
    AtomForces A t u v τ := programForces_mono A _ _ _ h hf

theorem atomForces_regular (A : Set ℕ) {n : ℕ} (t u : ProgramTerm (Fin n))
    (v : Fin n → ℕ) (σ : List Bool) :
    AtomForces A t u v σ ↔ ∀ τ, σ <+: τ → ∃ ρ, τ <+: ρ ∧ AtomForces A t u v ρ :=
  programForces_regular A _ _ _ σ


/-- The compiler's list encoding is primitive recursive on original valuations. -/
theorem primrec_codeValuation {n : ℕ} : Primrec (@codeValuation n) :=
  Primrec.encode.comp (Primrec.list_ofFn (fun i => Primrec.fin_app.comp .id (.const i)))


/-- Malformed or missing list entries are assigned the original numeral zero.
No nonempty-variable or positive-arity hypothesis is used. -/
def readAtomValuation (n a : ℕ) : Fin n → ℕ :=
  readValuation n a

theorem primrec_readAtomValuation (n : ℕ) : Primrec (readAtomValuation n) :=
  Primrec.fin_curry.mpr ((Primrec.fin_curry₁.mpr
    (fun i => primrec_valuationEntry i)).comp .snd .fst)

/-- Uniform conversion from encoded prefixes and valuations to the compiler input encoding. -/
def atomInputIndex (n a : ℕ) : ℕ :=
  Nat.pair a.unpair.1 (codeValuation (readAtomValuation n a.unpair.2))

theorem primrec_atomInputIndex (n : ℕ) : Primrec (atomInputIndex n) :=
  Primrec₂.natPair.comp (Primrec.fst.comp Primrec.unpair)
    (primrec_codeValuation.comp ((primrec_readAtomValuation n).comp
      (Primrec.snd.comp Primrec.unpair)))

def atomForcesSet (A : Set ℕ) {n : ℕ} (t u : ProgramTerm (Fin n)) : Set ℕ :=
  {a | AtomForces A t u (readAtomValuation n a.unpair.2) ((decodeList (α := Bool)) a.unpair.1)}

/-- The complement of forcing is genuinely enumerable in the original base, uniformly in the
original finite word and original natural valuation. -/
theorem relativeRE_compl_atomForcesSet (A : Set ℕ) {n : ℕ}
    (t u : ProgramTerm (Fin n)) : RelativeRE A (atomForcesSet A t u)ᶜ := by
  have h := (relativeRE_negativeExtensionSet A (termCode t) (termCode u)).preimage
    (primrec_atomInputIndex n).to_comp
  simpa only [atomForcesSet, Set.compl_ofPred, AtomForces, ProgramForces, not_not,
    Set.preimage_ofPred_eq, negativeExtensionSet, atomInputIndex, Nat.unpair_pair] using h

/-- Actual uniform one-jump arithmetic atomic forcing predicate. -/
theorem atomForcesSet_reducible_jump (A : Set ℕ) {n : ℕ}
    (t u : ProgramTerm (Fin n)) : SetReducible (atomForcesSet A t u) (setJump A) :=
  reducible_jump_of_compl_relativeRE (relativeRE_compl_atomForcesSet A t u)


end TuringJump.Coding.ArithmeticCohen
