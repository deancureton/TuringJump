module

public import TuringJump.Models.SetForcing.LogicalExpansion
public import TuringJump.Models.SetForcing.LogicalDense

/-! Concrete countably many binary operators for constructing logical forcing
hulls. The logical dense operators use actual external forcing, and their
eventual transport to the collapsed ground remains a separate theorem. -/

@[expose] public section
namespace TuringJump.Models.SetForcing
open scoped Classical

variable {P : ZFSet} [Preorder (CodedCondition P)]

noncomputable def logicalHullFunctions : ℕ → ZFSet → ZFSet → ZFSet
  | 0 => ZFSet.pair
  | 1 => codedCheck
  | 2 => codedUncheck
  | 3 => codedGenericName
  | 4 => EqDecision (P := P)
  | 5 => fun p t =>
      if hp : p ∈ P then
        memWitnessDense ⟨p,hp⟩ (CodedCohen.decodeNamePair t).1 (CodedCohen.decodeNamePair t).2
      else ∅
  | k + 6 => fun a p =>
      match Encodable.decode (α := Bool × (Σ n, CodedCohen.Formula n)) k with
      | none => ∅
      | some (false,t) => logicalDecision (P := P) Set.univ t.2 (CodedCohen.valuationDecode t.1 a)
      | some (true,⟨0,_⟩) => ∅
      | some (true,⟨n+1,φ⟩) =>
          if hp : p ∈ P then
            allCounterexampleDense Set.univ φ (CodedCohen.valuationDecode n a) ⟨p,hp⟩
          else ∅


theorem logicalHullFunctions_witness (p : CodedCondition P) (sigma tau : ZFSet) :
    logicalHullFunctions (P := P) 5 p.val (ZFSet.pair sigma tau) =
      memWitnessDense p sigma tau := by
  simp only [logicalHullFunctions, dite_eq_left p.mem, CodedCohen.decodeNamePair_pair]


theorem logicalHullFunctions_decision {n : ℕ} (φ : CodedCohen.Formula n)
    (v : Fin n → ZFSet) (b : ZFSet) :
    logicalHullFunctions (P := P)
      (Encodable.encode (false,(⟨n,φ⟩ : Σ n, CodedCohen.Formula n)) + 6) (CodedCohen.valuationCode v) b =
      logicalDecision (P := P) Set.univ φ v := by
  simp only [logicalHullFunctions,Encodable.encodek,CodedCohen.valuationDecode_code]

theorem logicalHullFunctions_counterexample {n : ℕ} (φ : CodedCohen.Formula (n+1))
    (v : Fin n → ZFSet) (p : CodedCondition P) :
    logicalHullFunctions (P := P)
      (Encodable.encode (true,(⟨n+1,φ⟩ : Σ n, CodedCohen.Formula n)) + 6) (CodedCohen.valuationCode v) p.val =
      allCounterexampleDense Set.univ φ v p := by
  simp only [logicalHullFunctions,Encodable.encodek,CodedCohen.valuationDecode_code,dite_eq_left p.mem]


end TuringJump.Models.SetForcing
