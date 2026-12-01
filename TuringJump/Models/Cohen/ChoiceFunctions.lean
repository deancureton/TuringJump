module

public import TuringJump.Models.ForcingNames.Bounds
public import TuringJump.Models.Cohen.FormulaSemantics
public import TuringJump.Models.Cohen.LogicalExpansion
public import TuringJump.Models.Ordinals.Surjection
public import TuringJump.Models.Cohen.ValuationGraphName

/-! Actual ordinal-cover and valuation-graph operators. Expanded LS retains
their original outputs; specific collapse lemmas establish native meaning. -/

@[expose] public section
namespace TuringJump.Models.CodedCohen

noncomputable def choiceNameFunctions : ℕ → ZFSet → ZFSet → ZFSet
  | 0 => fun B _ => ordinalCoverOrdinal B
  | 1 => fun B _ => ordinalCoverGraph B
  | 2 => valuationGraphName
  | 3 => valuationGraphUnentry
  | _+4 => fun _ _ => ∅


end TuringJump.Models.CodedCohen
