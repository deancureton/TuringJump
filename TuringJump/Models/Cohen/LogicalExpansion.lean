module

public import TuringJump.Models.Forcing.ValuationCode
public import TuringJump.Models.Cohen.LogicalCountable

/-! A unary-relation language for natural-number-coded logical symbols. -/

@[expose] public section
namespace TuringJump.Models.CodedCohen

noncomputable instance logicalFormulaEncodable : Encodable (Σ n, Formula n) :=
  Encodable.ofCountable _

noncomputable def logicalSymbol {n : ℕ} (φ : Formula n) : ℕ :=
  Encodable.encode (⟨n,φ⟩ : Σ n, Formula n) + 2


end TuringJump.Models.CodedCohen
