module

public import TuringJump.Models.DefinableHierarchy.StageFormula
public import Mathlib.SetTheory.ZFC.VonNeumann
public import TuringJump.Models.DefinableHierarchy.Ordinals
public import TuringJump.Models.Canonical.ArithmeticParametersFormula

/-! Finite formulas for hierarchy-stage membership and the hierarchy union, with canonical arithmetic parameters bound internally. -/

@[expose] public section

namespace TuringJump.Models.DefinableSubsets
open FirstOrder FirstOrder.Language SetSatisfaction
open Coding.TransitiveWellFounded


/-- Slots omega, zero, addition, multiplication, seed, candidate member.
The ordinal and its actual level are both existentially bound. -/
noncomputable def uniformUniverseMemberFormula : membershipLanguage.Formula (Fin 6) :=
  ((ordinalFormula (Sum.inr (0 : Fin 2))) ⊓
    ((uniformHierarchyStageFormula.relabel
      ![Sum.inl 0,Sum.inl 1,Sum.inl 2,Sum.inl 3,Sum.inl 4,Sum.inr 0,Sum.inr 1]) ⊓
      memFormula (Sum.inl 5) (Sum.inr 1))).iExs (Fin 2)


end TuringJump.Models.DefinableSubsets

namespace TuringJump.Models
open FirstOrder FirstOrder.Language
open SetSatisfaction DefinableSubsets


/-- Bind all four arithmetic objects, recognized by one fixed pure formula. -/
noncomputable def bindCanonicalArithmetic {α : Type}
    (phi : membershipLanguage.Formula (Fin 4 ⊕ α)) : membershipLanguage.Formula α :=
  ((canonicalArithmeticParametersFormula.relabel Sum.inr) ⊓
    phi.relabel (Sum.swap)).iExs (Fin 4)


/-- Pure membership syntax, slots seed, ordinal, stage value. -/
noncomputable def pureHierarchyStageFormula : membershipLanguage.Formula (Fin 3) :=
  bindCanonicalArithmetic (uniformHierarchyStageFormula.relabel
    ![Sum.inl 0,Sum.inl 1,Sum.inl 2,Sum.inl 3,Sum.inr 0,Sum.inr 1,Sum.inr 2])

/-- Pure membership syntax, slots seed and original class member. -/
noncomputable def pureUniverseMemberFormula : membershipLanguage.Formula (Fin 2) :=
  bindCanonicalArithmetic (uniformUniverseMemberFormula.relabel
    ![Sum.inl 0,Sum.inl 1,Sum.inl 2,Sum.inl 3,Sum.inr 0,Sum.inr 1])


end TuringJump.Models
