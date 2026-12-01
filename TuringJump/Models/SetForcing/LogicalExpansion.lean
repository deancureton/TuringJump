module

public import TuringJump.Models.SetForcing.Logical
public import TuringJump.Models.SetForcing.ClauseFormula
public import TuringJump.Models.Cohen.LogicalExpansion

/-! Actual logical forcing predicate expansion for arbitrary original P,
using the same original formula-symbol and finite-valuation coding. -/

@[expose] public section
namespace TuringJump.Models.SetForcing

variable {P : ZFSet} [Preorder (CodedCondition P)]

/-- Symbols 0/1 retain atomic forcing. Every further decoded symbol names an
actual logical forcing predicate on a coded finite valuation. -/
noncomputable def logicalClausePredicates : ℕ → ZFSet → ZFSet → ZFSet → Prop
  | 0 => (atomicClausePredicates (P := P)) 0
  | 1 => (atomicClausePredicates (P := P)) 1
  | k + 2 => fun p a _ =>
      match Encodable.decode (α := Σ n, CodedCohen.Formula n) k with
      | none => False
      | some t => ∃ hp : p ∈ P,
          Forces Set.univ t.2 (CodedCohen.valuationDecode t.1 a) ⟨p,hp⟩

theorem logicalClausePredicates_zero (p σ τ : ZFSet) :
    logicalClausePredicates (P := P) 0 p σ τ ↔ (atomicClausePredicates (P := P)) 0 p σ τ := Iff.rfl

theorem logicalClausePredicates_one (p σ τ : ZFSet) :
    logicalClausePredicates (P := P) 1 p σ τ ↔ (atomicClausePredicates (P := P)) 1 p σ τ := Iff.rfl

theorem logicalClausePredicates_symbol {n : ℕ} (φ : CodedCohen.Formula n)
    (p : CodedCondition P) (a d : ZFSet) :
    logicalClausePredicates (P := P) (CodedCohen.logicalSymbol φ) p.val a d ↔
      Forces Set.univ φ (CodedCohen.valuationDecode n a) p := by
  simp only [CodedCohen.logicalSymbol,logicalClausePredicates,Encodable.encodek]
  exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨p.mem,h⟩⟩

theorem logicalClausePredicates_code {n : ℕ} (φ : CodedCohen.Formula n)
    (p : CodedCondition P) (v : Fin n → ZFSet) (d : ZFSet) :
    logicalClausePredicates (P := P) (CodedCohen.logicalSymbol φ) p.val (CodedCohen.valuationCode v) d ↔
      Forces Set.univ φ v p := by
  rw [logicalClausePredicates_symbol,CodedCohen.valuationDecode_code]

end TuringJump.Models.SetForcing
