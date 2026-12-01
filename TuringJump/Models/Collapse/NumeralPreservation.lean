module

public import TuringJump.Models.Collapse.CheckNames

/-! The collapse fixes every finite ordinal retained by the elementary submodel. -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language

theorem collapseElement_numeral
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (hn : ∀ n, finiteOrdinal n ∈ S) (n : ℕ) :
    collapseElement e ⟨finiteOrdinal n,hn n⟩ = (finiteOrdinal n).value :=
  modelCollapse_numeralIndex e hn n


end TuringJump.Models
