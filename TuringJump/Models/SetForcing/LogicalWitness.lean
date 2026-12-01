module

public import TuringJump.Models.SetForcing.LogicalExpansion

/-! Original logical forcing name witnesses retained by the same expanded
literal membership interpretation for an arbitrary original set-coded poset. -/

@[expose] public section
namespace TuringJump.Models.SetForcing
open FirstOrder FirstOrder.Language

variable {P : ZFSet} [Preorder (CodedCondition P)]

/-- Parameters are the original condition, valuation code, and an unused dummy.
The single bound variable is the new original name. -/
private def logicalWitnessFormula (k : ℕ) :
    expandedMembershipLanguage.Formula (Fin 3) :=
  (Relations.boundedFormula (L := expandedMembershipLanguage)
    (Sum.inr (⟨k, rfl⟩ : membershipExpansionLanguage.Relations 3))
    ![Term.var (Sum.inl 0),
      Term.func (Sum.inr (⟨0, rfl⟩ : membershipExpansionLanguage.Functions 2))
        ![Term.var (Sum.inl 1), Term.var (Sum.inr 0)],
      Term.var (Sum.inl 2)]).ex

private theorem logicalWitnessFormula_ambient
    (f : ℕ → ZFSet → ZFSet → ZFSet)
    (hfPair : ∀ a b, f 0 a b = ZFSet.pair a b)
    {n : ℕ} (φ : CodedCohen.Formula (n+1)) (q : CodedCondition P)
    (v : Fin n → ZFSet) (d : ZFSet) :
    letI := membershipExpansionStructure (logicalClausePredicates (P := P)) f
    (logicalWitnessFormula (CodedCohen.logicalSymbol φ)).Realize
      ![SetUniverse.mk q.val, SetUniverse.mk (CodedCohen.valuationCode v), SetUniverse.mk d] ↔
      ∃ τ : ZFSet, Forces Set.univ φ (Fin.snoc v τ) q := by
  let := membershipExpansionStructure (logicalClausePredicates (P := P)) f
  rw [logicalWitnessFormula, Formula.Realize, BoundedFormula.realize_ex]
  change (∃ τ : SetUniverse, (logicalClausePredicates (P := P)) (CodedCohen.logicalSymbol φ) q.val
    (f 0 (CodedCohen.valuationCode v) τ.value) d) ↔ _
  simp_rw [hfPair, ← CodedCohen.valuationCode_snoc, logicalClausePredicates_code]
  exact ⟨fun ⟨τ,h⟩ => ⟨τ.value,h⟩, fun ⟨τ,h⟩ => ⟨⟨τ⟩,h⟩⟩

private theorem logicalWitnessFormula_hull
    (f : ℕ → ZFSet → ZFSet → ZFSet)
    (hfPair : ∀ a b, f 0 a b = ZFSet.pair a b) :
    letI := membershipExpansionStructure (logicalClausePredicates (P := P)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      {n : ℕ} (φ : CodedCohen.Formula (n+1)) (q : CodedCondition P)
      (v : Fin n → ZFSet) (p a d : expandedMembershipReduct T)
      (_hp : p.val.value = q.val) (_ha : a.val.value = CodedCohen.valuationCode v),
      letI := expandedMembershipReductStructure T
      (logicalWitnessFormula (CodedCohen.logicalSymbol φ)).Realize ![p,a,d] ↔
        ∃ τ : expandedMembershipReduct T,
          Forces Set.univ φ (Fin.snoc v τ.val.value) q := by
  let := membershipExpansionStructure (logicalClausePredicates (P := P)) f
  intro T n φ q v p a d hp ha
  let := expandedMembershipReductStructure T
  rw [logicalWitnessFormula, Formula.Realize, BoundedFormula.realize_ex]
  change (∃ τ : expandedMembershipReduct T,
    (logicalClausePredicates (P := P)) (CodedCohen.logicalSymbol φ) p.val.value
      (f 0 a.val.value τ.val.value) d.val.value) ↔ _
  simp_rw [hp, ha, hfPair, ← CodedCohen.valuationCode_snoc, logicalClausePredicates_code]

/-- Expanded elementarity retains actual logical forcing name witnesses for any
formula, including a negated formula. Conditions and names are the original
ambient objects; only the existential name witness is restricted to the hull. -/
theorem hull_forcesWitness_iff
    (f : ℕ → ZFSet → ZFSet → ZFSet)
    (hfPair : ∀ a b, f 0 a b = ZFSet.pair a b) :
    letI := membershipExpansionStructure (logicalClausePredicates (P := P)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (_hn : ∀ n, finiteOrdinal n ∈ expandedMembershipReduct T)
      (_hcond : ∀ p : CodedCondition P, SetUniverse.mk p.val ∈ expandedMembershipReduct T)
      (q : CodedCondition P) {n : ℕ} (φ : CodedCohen.Formula (n+1))
      (v : Fin n → expandedMembershipReduct T),
      (∃ τ : ZFSet, Forces Set.univ φ
        (Fin.snoc (fun i => (v i).val.value) τ) q) ↔
      ∃ τ : expandedMembershipReduct T, Forces Set.univ φ
        (Fin.snoc (fun i => (v i).val.value) τ.val.value) q := by
  let := membershipExpansionStructure (logicalClausePredicates (P := P)) f
  intro T _hn hcond q n φ v
  let := expandedMembershipReductStructure T
  let p : expandedMembershipReduct T := ⟨⟨q.val⟩,hcond q⟩
  let a := CodedCohen.valuationCodeHull (expandedMembershipReduct T) _hn v
  let d : expandedMembershipReduct T := ⟨finiteOrdinal 0, _hn 0⟩
  have ht := expandedMembershipReduct_map_formula T
    (logicalWitnessFormula (CodedCohen.logicalSymbol φ)) ![p,a,d]
  have hv : (fun i => (![p,a,d] i).val) =
      ![SetUniverse.mk q.val,
        SetUniverse.mk (CodedCohen.valuationCode (fun i => (v i).val.value)), d.val] := by
    funext i
    fin_cases i <;> rfl
  rw [hv, logicalWitnessFormula_ambient f hfPair] at ht
  exact ht.trans (logicalWitnessFormula_hull f hfPair T φ q _ p a d rfl rfl)

end TuringJump.Models.SetForcing
