module

public import TuringJump.Models.SetForcing.LogicalExpansion
public import TuringJump.Models.Cohen.LogicalHullAll

/-! Actual universal forcing clauses retained by expanded elementarity for
arbitrary original set-coded P. The existing literal universal syntax is reused. -/

@[expose] public section
namespace TuringJump.Models.SetForcing
open FirstOrder FirstOrder.Language

variable {P : ZFSet} [Preorder (CodedCondition P)]

/-- Exact ambient interpretation of the finite literal universal clause. -/
theorem logicalAllClause_actual (f : ℕ → ZFSet → ZFSet → ZFSet)
    (hfPair : ∀ a b, f 0 a b = ZFSet.pair a b) :
    letI := membershipExpansionStructure (logicalClausePredicates (P := P)) f
    ∀ {n : ℕ} (φ : CodedCohen.Formula (n + 1)) (p : CodedCondition P)
      (v : Fin n → ZFSet) (d : ZFSet),
    (CodedCohen.logicalAllClause φ).Realize Empty.elim
      ![SetUniverse.mk p.val, SetUniverse.mk (CodedCohen.valuationCode v), SetUniverse.mk d] ↔
      ∀ τ : ZFSet, Forces Set.univ φ (Fin.snoc v τ) p := by
  let := membershipExpansionStructure (logicalClausePredicates (P := P)) f
  intro n φ p v d
  change (∀ τ : SetUniverse,
    logicalClausePredicates (P := P) (CodedCohen.logicalSymbol φ) p.val
      (f 0 (CodedCohen.valuationCode v) τ.value) d) ↔ _
  simp only [hfPair, ← CodedCohen.valuationCode_snoc, logicalClausePredicates_code]
  exact ⟨fun h τ => h ⟨τ⟩, fun h τ => h τ.value⟩

/-- Exact restricted interpretation; the quantifier ranges over the hull. -/
theorem hull_logicalAllClause_realize (f : ℕ → ZFSet → ZFSet → ZFSet)
    (hfPair : ∀ a b, f 0 a b = ZFSet.pair a b) :
    letI := membershipExpansionStructure (logicalClausePredicates (P := P)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (hn : ∀ k, finiteOrdinal k ∈ expandedMembershipReduct T)
      (hcond : ∀ p : CodedCondition P, SetUniverse.mk p.val ∈ expandedMembershipReduct T)
      {n : ℕ} (φ : CodedCohen.Formula (n + 1)) (p : CodedCondition P)
      (v : Fin n → expandedMembershipReduct T) (d : expandedMembershipReduct T),
    letI := expandedMembershipReductStructure T
    (CodedCohen.logicalAllClause φ).Realize Empty.elim
      ![(⟨⟨p.val⟩, hcond p⟩ : expandedMembershipReduct T), CodedCohen.valuationCodeHull (expandedMembershipReduct T) hn v, d] ↔
      ∀ τ : expandedMembershipReduct T,
        Forces Set.univ φ (Fin.snoc (fun i => (v i).val.value) τ.val.value) p := by
  let := membershipExpansionStructure (logicalClausePredicates (P := P)) f
  intro T hn hcond n φ p v d
  let := expandedMembershipReductStructure T
  change (∀ τ : expandedMembershipReduct T,
    logicalClausePredicates (P := P) (CodedCohen.logicalSymbol φ) p.val
      (f 0 (CodedCohen.valuationCode (fun i => (v i).val.value)) τ.val.value) d.val.value) ↔ _
  simp only [hfPair, ← CodedCohen.valuationCode_snoc, logicalClausePredicates_code]

/-- Universal forcing over all original names is equivalent to its universal
clause over hull names. The reverse direction uses actual expanded elementarity. -/
theorem hull_forcesAll_iff (f : ℕ → ZFSet → ZFSet → ZFSet)
    (hfPair : ∀ a b, f 0 a b = ZFSet.pair a b) :
    letI := membershipExpansionStructure (logicalClausePredicates (P := P)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (_hn : ∀ k, finiteOrdinal k ∈ expandedMembershipReduct T)
      (_hcond : ∀ p : CodedCondition P, SetUniverse.mk p.val ∈ expandedMembershipReduct T)
      {n : ℕ} (φ : CodedCohen.Formula (n + 1)) (p : CodedCondition P)
      (v : Fin n → expandedMembershipReduct T),
    Forces Set.univ (CodedCohen.Formula.all φ) (fun i => (v i).val.value) p ↔
      ∀ τ : expandedMembershipReduct T,
        Forces Set.univ φ (Fin.snoc (fun i => (v i).val.value) τ.val.value) p := by
  let := membershipExpansionStructure (logicalClausePredicates (P := P)) f
  intro T hn hcond n φ p v
  let := expandedMembershipReductStructure T
  let d : expandedMembershipReduct T := ⟨finiteOrdinal 0, hn 0⟩
  let w : Fin 3 → expandedMembershipReduct T :=
    ![(⟨⟨p.val⟩, hcond p⟩ : expandedMembershipReduct T), CodedCohen.valuationCodeHull (expandedMembershipReduct T) hn v, d]
  have h : (CodedCohen.logicalAllFormula φ).Realize (fun i => (w i).val) ↔
      (CodedCohen.logicalAllFormula φ).Realize w :=
    expandedMembershipReduct_map_formula T (CodedCohen.logicalAllFormula φ) w
  rw [CodedCohen.logicalAllFormula_realize, CodedCohen.logicalAllFormula_realize] at h
  have hw : (fun i => (w i).val) =
      ![SetUniverse.mk p.val, SetUniverse.mk (CodedCohen.valuationCode (fun i => (v i).val.value)),
        SetUniverse.mk d.val.value] := by
    funext i
    fin_cases i <;> rfl
  rw [hw, logicalAllClause_actual f hfPair] at h
  change (∀ τ : ZFSet, _) ↔ _ at h
  rw [hull_logicalAllClause_realize f hfPair T hn hcond φ p v d] at h
  simpa only [Forces, Set.mem_univ, forall_const] using h

end TuringJump.Models.SetForcing
