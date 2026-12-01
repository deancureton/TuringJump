module

public import TuringJump.Models.Persistent.GraphFiniteStageFormula
public import TuringJump.Models.Native.CanonicalGraphRealization
public import TuringJump.Models.Native.AutomorphismFormula

/-! Finite forcing-syntax codes for stage definitions and current automorphisms,
with realization lemmas relating them to their membership formulas. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.PersistentGraphDefinitionForcing
open FirstOrder FirstOrder.Language SetForcing
open DefinabilityName DefinabilityName.CanonicalCollapse

noncomputable def finiteStageDefinitionCode : CodedCohen.Formula 2 :=
  CodedCohen.Formula.ofMembership
    (BoundedFormula.relabel (n := 2) (k := 0) Sum.inr
      FiniteStageDefinition.finiteStageDefinitionFormula)

theorem finiteStageDefinitionCode_realize (N : ZFSet)
    (v : Fin 2 → membershipSetStructure N) :
    finiteStageDefinitionCode.Realize N (fun i => (v i).val.value) ↔
      FiniteStageDefinition.finiteStageDefinitionFormula.Realize v := by
  rw [finiteStageDefinitionCode,CodedCohen.Formula.realize_ofMembership,
    Formula.realize_relabel_sumInr]

noncomputable def currentAutomorphismCode : CodedCohen.Formula 2 :=
  CodedCohen.Formula.ofMembership
    (BoundedFormula.relabel (n := 2) (k := 0) Sum.inr
      (NativeAutomorphism.currentAutomorphismFormula (0 : Fin 2) 1))

theorem currentAutomorphismCode_realize (N : ZFSet)
    (v : Fin 2 → membershipSetStructure N) :
    currentAutomorphismCode.Realize N (fun i => (v i).val.value) ↔
      (NativeAutomorphism.currentAutomorphismFormula (0 : Fin 2) 1).Realize v := by
  rw [currentAutomorphismCode,CodedCohen.Formula.realize_ofMembership,
    Formula.realize_relabel_sumInr]

end TuringJump.Models.PersistentGraphDefinitionForcing
