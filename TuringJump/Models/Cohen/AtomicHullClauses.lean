module

public import TuringJump.Models.Cohen.AtomicClauseFormula

/-! Exact recursive atomic forcing clauses in an actual expanded elementary
hull. Name witnesses range over the hull; conditions range over the original
condition set. No transitivity or closure under all subnames is assumed. -/

@[expose] public section
namespace TuringJump.Models.CodedCohen
open FirstOrder FirstOrder.Language

section RestrictedInterpretation
variable (R : ℕ → ZFSet → ZFSet → ZFSet → Prop)
    (f : ℕ → ZFSet → ZFSet → ZFSet)
@[simp] theorem hull_clauseMem_realize {n} (a b : Fin n)
    : letI := membershipExpansionStructure R f
      ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
        (v : Fin n → expandedMembershipReduct T),
      letI := expandedMembershipReductStructure T
    (clauseMem a b).Realize Empty.elim v ↔ (v a).val.value ∈ (v b).val.value := by
  let := membershipExpansionStructure R f
  intro T v
  let := expandedMembershipReductStructure T
  rfl

/-- Even the auxiliary quantifiers inside the literal pair test retain their
ambient meaning, by elementarity. This does not assert transitivity. -/
@[simp] theorem hull_clausePairMem_realize {n} (a x y : Fin n)
    : letI := membershipExpansionStructure R f
      ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
        (v : Fin n → expandedMembershipReduct T),
      letI := expandedMembershipReductStructure T
    (clausePairMem a x y).Realize Empty.elim v ↔
      ZFSet.pair (v x).val.value (v y).val.value ∈ (v a).val.value := by
  let := membershipExpansionStructure R f
  intro T v
  let := expandedMembershipReductStructure T
  let : (LHom.sumInl : membershipLanguage →ᴸ expandedMembershipLanguage).IsExpansionOn
      (expandedMembershipReduct T) :=
    { map_onFunction := fun g => isEmptyElim g
      map_onRelation := fun r w => by cases r; rfl }
  rw [clausePairMem, LHom.realize_onBoundedFormula]
  have h := (expandedMembershipReduct T).subtype.map_boundedFormula
    (DeltaZero.pairMemTest a x y).compile Empty.elim v
  have ha := clausePairMem_realize R f a x y (fun i => (v i).val)
  rw [clausePairMem, LHom.realize_onBoundedFormula] at ha
  exact h.symm.trans ha

@[simp] theorem hull_clauseRel_realize {n} (k : ℕ) (a b c : Fin n)
    : letI := membershipExpansionStructure R f
      ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
        (v : Fin n → expandedMembershipReduct T),
      letI := expandedMembershipReductStructure T
    (clauseRel k a b c).Realize Empty.elim v ↔
      R k (v a).val.value (v b).val.value (v c).val.value := by
  let := membershipExpansionStructure R f
  intro T v
  let := expandedMembershipReductStructure T
  rfl

/-- Literal membership-clause satisfaction on the restricted carrier. -/
theorem hull_atomicMemClause_realize :
    letI := membershipExpansionStructure R f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (v : Fin 5 → expandedMembershipReduct T),
    letI := expandedMembershipReductStructure T
    atomicMemClause.Realize Empty.elim v ↔
      ∀ q : expandedMembershipReduct T, q.val.value ∈ (v 3).val.value →
        ZFSet.pair q.val.value (v 0).val.value ∈ (v 4).val.value →
        ∃ s : expandedMembershipReduct T, s.val.value ∈ (v 3).val.value ∧
          ZFSet.pair s.val.value q.val.value ∈ (v 4).val.value ∧
          ∃ rho r : expandedMembershipReduct T, r.val.value ∈ (v 3).val.value ∧
            ZFSet.pair rho.val.value r.val.value ∈ (v 2).val.value ∧
            ZFSet.pair s.val.value r.val.value ∈ (v 4).val.value ∧
            R 0 s.val.value (v 1).val.value rho.val.value := by
  let := membershipExpansionStructure R f
  intro T v
  let := expandedMembershipReductStructure T
  simp only [atomicMemClause, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    hull_clauseMem_realize, hull_clausePairMem_realize, hull_clauseRel_realize]
  rfl

/-- Each equality side quantifies over hull names, with literal pair membership. -/
theorem hull_atomicEqSide_realize (sigma tau : Fin 5)
    : letI := membershipExpansionStructure R f
      ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
        (v : Fin 5 → expandedMembershipReduct T),
      letI := expandedMembershipReductStructure T
    (atomicEqSide sigma tau).Realize Empty.elim v ↔
      ∀ rho r : expandedMembershipReduct T, r.val.value ∈ (v 3).val.value →
        ZFSet.pair rho.val.value r.val.value ∈ (v sigma).val.value →
        ∀ q : expandedMembershipReduct T, q.val.value ∈ (v 3).val.value →
          ZFSet.pair q.val.value (v 0).val.value ∈ (v 4).val.value →
          ZFSet.pair q.val.value r.val.value ∈ (v 4).val.value →
          R 1 q.val.value rho.val.value (v tau).val.value := by
  let := membershipExpansionStructure R f
  intro T v
  let := expandedMembershipReductStructure T
  simp only [atomicEqSide, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    hull_clauseMem_realize, hull_clausePairMem_realize, hull_clauseRel_realize,
    Fin.snoc_castSucc]
  rfl

end RestrictedInterpretation

end TuringJump.Models.CodedCohen
