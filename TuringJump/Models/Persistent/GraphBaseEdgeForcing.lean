module

public import TuringJump.Models.Persistent.GraphDefinitionForcing
public import TuringJump.Models.Arithmetic.ProgramImage

/-! A finite forcing-syntax code for the inverse first-jump edge of a
persistent graph, with its realization lemma. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.PersistentGraphBaseEdgeForcing
open FirstOrder FirstOrder.Language SetForcing ClassicalDegree
open DefinabilityName DefinabilityName.CanonicalCollapse PersistentGraphDefinitionForcing

/-- Slots are original omega, original B, original first-jump real, same graph. -/
noncomputable def baseEdgeCode : CodedCohen.Formula 4 :=
  CodedCohen.Formula.ofMembership
    (BoundedFormula.relabel (n := 4) (k := 0) Sum.inr
      (ProgramImage.fullDegreeEdgeFormula (0 : Fin 4) 1 2 3))

theorem baseEdgeCode_realize (N : ZFSet) (v : Fin 4 → membershipSetStructure N) :
    baseEdgeCode.Realize N (fun i => (v i).val.value) ↔
      (ProgramImage.fullDegreeEdgeFormula (0 : Fin 4) 1 2 3).Realize v := by
  rw [baseEdgeCode,CodedCohen.Formula.realize_ofMembership,Formula.realize_relabel_sumInr]

end TuringJump.Models.PersistentGraphBaseEdgeForcing
