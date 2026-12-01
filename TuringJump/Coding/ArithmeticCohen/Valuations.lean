module

public import TuringJump.Coding.OracleArithmetic.TermPrograms

/-! Actual finite valuation coding for arithmetic Cohen forcing decisions. -/

@[expose] public section
namespace TuringJump.Coding.OracleArithmetic

/-- Decode all original labels through one fixed finite enumeration. Invalid
numeric codes retain the original zero-default finite-list semantics. -/
noncomputable def finiteValuation (α : Type) [Fintype α] (k : ℕ) : α → ℕ :=
  readValuation (Fintype.card α) k ∘ Fintype.equivFin α

noncomputable def finiteValuationCode {α : Type} [Fintype α] (v : α → ℕ) : ℕ :=
  codeValuation (v ∘ (Fintype.equivFin α).symm)

@[simp] theorem finiteValuation_code {α : Type} [Fintype α] (v : α → ℕ) :
    finiteValuation α (finiteValuationCode v) = v := by
  funext i
  simp [finiteValuation,finiteValuationCode]

/-- One original coordinate is read by an actual primitive recursive map. -/
theorem primrec_finiteValuationEntry {α : Type} [Fintype α] (i : α) :
    Primrec (fun k => finiteValuation α k i) :=
  primrec_valuationEntry (Fintype.equivFin α i)

/-- A quantifier introduces its original new numeric value and retains every old coordinate. The
numeric input is (old valuation code,new value). -/
noncomputable def extendValuationCode (α : Type) [Fintype α] (p : ℕ × ℕ) : ℕ :=
  finiteValuationCode (Formula.extend p.2 (finiteValuation α p.1))

@[simp] theorem finiteValuation_extendValuationCode {α : Type} [Fintype α] (p : ℕ × ℕ) :
    finiteValuation (Option α) (extendValuationCode α p) =
      Formula.extend p.2 (finiteValuation α p.1) := finiteValuation_code _

/-- The quantifier's valuation reindexing is jointly primitive recursive in
the original valuation code and its new value. -/
theorem primrec_extendValuationCode (α : Type) [Fintype α] :
    Primrec (extendValuationCode α) := by
  unfold extendValuationCode finiteValuationCode codeValuation
  apply Primrec.encode.comp
  apply Primrec.list_ofFn
  intro i
  cases h : (Fintype.equivFin (Option α)).symm i with
  | none => simpa only [Function.comp_apply,h,Formula.extend,Option.elim_none] using
      (Primrec.snd : Primrec (fun p : ℕ × ℕ => p.2))
  | some a => simpa only [Function.comp_apply,h,Formula.extend,Option.elim_some] using
      (primrec_finiteValuationEntry a).comp Primrec.fst

end TuringJump.Coding.OracleArithmetic
