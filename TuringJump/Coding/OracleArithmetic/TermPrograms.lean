module

public import TuringJump.Computability.Encoding
public import TuringJump.Coding.OracleArithmetic.IndexFormula

/-! Structural compilation of the original primitive oracle-arithmetic terms.
One actual code takes the entire finite valuation as an encoded numeric input.
This is a computation compiler, not ordinary first-order formula elimination. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding.OracleArithmetic

/-- Malformed lists and missing coordinates give the actual numeral zero. -/
def readValuation (n k : ℕ) (i : Fin n) : ℕ :=
  ((((Encodable.decode k : Option (List ℕ)).getD [])[i.val]?).getD 0)

@[simp] theorem readValuation_codeValuation {n : ℕ} (v : Fin n → ℕ) :
    readValuation n (codeValuation v) = v := by
  funext i
  simp [readValuation,codeValuation]

theorem primrec_valuationEntry {n : ℕ} (i : Fin n) :
    Primrec (fun k => readValuation n k i) :=
  Primrec.option_getD.comp
    (Primrec.list_getElem?.comp
      (Primrec.option_getD.comp Primrec.decode (.const [])) (.const i.val)) (.const 0)

/-- A concrete oracle-independent coordinate selector for the numeric input. -/
noncomputable def valuationEntryCode {n : ℕ} (i : Fin n) : RelativeCode :=
  RelativeCode.ofPrimrec (primrec_valuationEntry i)

@[simp] theorem eval_valuationEntryCode {n : ℕ} (i : Fin n) (g : ℕ →. ℕ) (k : ℕ) :
    (valuationEntryCode i).eval g k = Part.some (readValuation n k i) :=
  RelativeCode.eval_ofPrimrec (primrec_valuationEntry i) g k

/-- Every syntax constructor is compiled into its original actual computation;
primitive program symbols use their already constructed relative-code syntax. -/
noncomputable def termCode {n : ℕ} : ProgramTerm (Fin n) → RelativeCode
  | .var i => valuationEntryCode i
  | .zero => .zero
  | .succ t => .comp .succ (termCode t)
  | .pair t u => .pair (termCode t) (termCode u)
  | .left t => .comp .left (termCode t)
  | .right t => .comp .right (termCode t)
  | .oracle t => .comp .oracle (termCode t)
  | .program c t => .comp c.toRelativeCode (termCode t)

/-- Exact semantics at every numeric input, including malformed encodings. -/
theorem eval_termCode_input {n : ℕ} (g : ℕ → ℕ) (t : ProgramTerm (Fin n)) (k : ℕ) :
    (termCode t).eval (fun i => Part.some (g i)) k =
      Part.some (t.eval (PrimitiveCode.eval g) g (readValuation n k)) := by
  induction t with
  | var i => exact eval_valuationEntryCode i _ k
  | zero => rfl
  | succ t ih =>
    rw [termCode,RelativeCode.eval_comp_at,ih,Part.bind_some]
    rfl
  | left t ih | right t ih | oracle t ih =>
    simp [termCode,RelativeCode.eval,ih,Part.bind_eq_bind,Term.eval]
  | pair t u ht hu =>
    simp [termCode,RelativeCode.eval,ht,hu,Seq.seq,Term.eval]
  | program c t ih =>
    rw [termCode,RelativeCode.eval_comp_at,ih,Part.bind_some]
    exact PrimitiveCode.eval_toRelativeCode g c _

/-- One fixed actual program handles all original valuations jointly, for every total oracle and
every original primitive oracle-arithmetic term. -/
theorem eval_termCode {n : ℕ} (g : ℕ → ℕ) (t : ProgramTerm (Fin n)) (v : Fin n → ℕ) :
    (termCode t).eval (fun i => Part.some (g i)) (codeValuation v) =
      Part.some (t.eval (PrimitiveCode.eval g) g v) := by
  simpa only [readValuation_codeValuation] using eval_termCode_input g t (codeValuation v)


end TuringJump.Coding.OracleArithmetic
