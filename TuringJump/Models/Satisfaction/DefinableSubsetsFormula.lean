module

public import TuringJump.Models.Satisfaction.RawFormula

/-! One fixed finite formula for the original collection of definable subsets.
Both raw truth and the finite assignment collection are existentially bound. -/

@[expose] public section
namespace TuringJump.Models.SetSatisfaction
open FirstOrder FirstOrder.Language

/-- Slots are omega, B, raw truth T and Def graph D. The finite assignment
collection is existentially bound and recognized by its literal formula. -/
noncomputable def rawDefGraphWithBoundAssignmentsFormula :
    membershipLanguage.Formula (Fin 4) :=
  ((InternalBoundedNatRecursion.assignmentCollectionFormula
      (Sum.inl (0 : Fin 4)) (Sum.inl 1) (Sum.inr ())) ⊓
    rawDefGraphFormula.relabel
      ![Sum.inl 0,Sum.inl 1,Sum.inr (),Sum.inl 2,Sum.inl 3]).iExs Unit

theorem realize_rawDefGraphWithBoundAssignmentsFormula {M : ZFSet}
    (v : Fin 4 → membershipSetStructure M) :
    rawDefGraphWithBoundAssignmentsFormula.Realize v ↔
      ∃ C : membershipSetStructure M,
        (InternalBoundedNatRecursion.assignmentCollectionFormula (0 : Fin 3) 1 2).Realize
          ![v 0,v 1,C] ∧ rawDefGraphFormula.Realize ![v 0,v 1,C,v 2,v 3] := by
  simp only [rawDefGraphWithBoundAssignmentsFormula,Formula.realize_iExs,
    Formula.realize_inf,Formula.realize_relabel]
  have he (C : Unit → membershipSetStructure M) :
      Sum.elim v C ∘ ![Sum.inl 0,Sum.inl 1,Sum.inr (),Sum.inl 2,Sum.inl 3] =
        ![v 0,v 1,C (),v 2,v 3] := by
    funext i
    fin_cases i <;> rfl
  have hc (C : Unit → membershipSetStructure M) :
      (InternalBoundedNatRecursion.assignmentCollectionFormula
        (Sum.inl (0 : Fin 4)) (Sum.inl 1) (Sum.inr ())).Realize (Sum.elim v C) ↔
      (InternalBoundedNatRecursion.assignmentCollectionFormula (0 : Fin 3) 1 2).Realize
        ![v 0,v 1,C ()] := by
    simp only [InternalBoundedNatRecursion.assignmentCollectionFormula,
      Formula.realize_iAlls,Formula.realize_iff,InternalBoundedNatRecursion.test,
      Formula.realize_relabel]
    apply forall_congr'
    intro x
    apply iff_congr
    · rfl
    · apply iff_of_eq
      congr 1
      funext i
      cases i with
      | inl i => exact i.elim
      | inr i => fin_cases i <;> rfl
  simp only [he,hc]
  exact ⟨fun ⟨C,hC,hD⟩ => ⟨C (),hC,hD⟩,fun ⟨C,hC,hD⟩ => ⟨fun _ => C,hC,hD⟩⟩


/-- Slots omega,zero,addition,multiplication,B,D. The actual raw truth set and
all supporting containers and graphs are bound inside this fixed finite AST. -/
noncomputable def uniformDefGraphFormula : membershipLanguage.Formula (Fin 6) :=
  ((uniformRawSatisfactionGraphFormula.relabel
      ![Sum.inl 0,Sum.inl 1,Sum.inl 2,Sum.inl 3,Sum.inl 4,Sum.inr ()]) ⊓
    (rawDefGraphWithBoundAssignmentsFormula.relabel
      ![Sum.inl 0,Sum.inl 4,Sum.inr (),Sum.inl 5])).iExs Unit

theorem realize_uniformDefGraphFormula {M : ZFSet}
    (v : Fin 6 → membershipSetStructure M) :
    uniformDefGraphFormula.Realize v ↔
      ∃ T : membershipSetStructure M,
        uniformRawSatisfactionGraphFormula.Realize ![v 0,v 1,v 2,v 3,v 4,T] ∧
        rawDefGraphWithBoundAssignmentsFormula.Realize ![v 0,v 4,T,v 5] := by
  simp only [uniformDefGraphFormula,Formula.realize_iExs,Formula.realize_inf,
    Formula.realize_relabel]
  have he (T : Unit → membershipSetStructure M) :
      Sum.elim v T ∘ ![Sum.inl 0,Sum.inl 1,Sum.inl 2,Sum.inl 3,Sum.inl 4,Sum.inr ()] =
        ![v 0,v 1,v 2,v 3,v 4,T ()] := by
    funext i
    fin_cases i <;> rfl
  have hd (T : Unit → membershipSetStructure M) :
      Sum.elim v T ∘ ![Sum.inl 0,Sum.inl 4,Sum.inr (),Sum.inl 5] =
        ![v 0,v 4,T (),v 5] := by
    funext i
    fin_cases i <;> rfl
  simp only [he,hd]
  exact ⟨fun ⟨T,hT,hD⟩ => ⟨T (),hT,hD⟩,fun ⟨T,hT,hD⟩ => ⟨fun _ => T,hT,hD⟩⟩


end TuringJump.Models.SetSatisfaction
