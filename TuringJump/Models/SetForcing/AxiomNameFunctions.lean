module

public import TuringJump.Models.SetForcing.PowersetName
public import TuringJump.Models.SetForcing.LogicalExpansion

/-! A countable family of name operators for Separation and powersets,
with the Separation operator identified at its designated index. -/

@[expose] public section
namespace TuringJump.Models.SetForcing

variable {P : ZFSet} [Preorder (CodedCondition P)]

noncomputable def axiomNameFunctions : ℕ → ZFSet → ZFSet → ZFSet
  | 0 => powersetName (P := P) Set.univ
  | k+1 => fun a σ =>
      match Encodable.decode (α := Σ n, CodedCohen.Formula n) k with
      | none => ∅
      | some ⟨0,_⟩ => ∅
      | some ⟨n+1,φ⟩ => separationName (P := P) Set.univ φ (CodedCohen.valuationDecode n a) σ


theorem axiomNameFunctions_separation {n} (φ : CodedCohen.Formula (n+1))
    (v : Fin n → ZFSet) (σ : ZFSet) :
    axiomNameFunctions (P := P) (Encodable.encode (⟨n+1,φ⟩ : Σ n, CodedCohen.Formula n) + 1)
      (CodedCohen.valuationCode v) σ = separationName (P := P) Set.univ φ v σ := by
  simp only [axiomNameFunctions,Encodable.encodek,CodedCohen.valuationDecode_code]


end TuringJump.Models.SetForcing
