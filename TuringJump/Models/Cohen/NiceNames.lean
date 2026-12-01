module

public import TuringJump.Models.Cohen.FormulaSemantics
public import TuringJump.Models.Cohen.NamePairDecoding
public import TuringJump.Models.Cohen.AtomicDenseHull
public import TuringJump.Coding.Binary.ChoiceReal
public import TuringJump.Models.ForcingNames.Bounds

/-! Bounded original names and their ground-model candidate sets.
The internal powerset used here is constructed from the ground model's actual
powerset axiom. It is not the ambient powerset, or a powerset in the extension.
-/

@[expose] public section
namespace TuringJump.Models.CodedCohen
open TuringJump.Models


/-- The actual internal powerset of a bound is a set of precisely the original
ground names lying below that bound. No extension powerset is assumed. -/
theorem exists_boundedNameCandidates {M B : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipTheory) (hB : B ∈ M) :
    ∃ C ∈ M, ∀ ν : ZFSet, ν ∈ C ↔ ν ∈ M ∧ ν ⊆ B := by
  obtain ⟨C, hCM, hC⟩ := transitiveModel_internalPowerset hM ht hB
  refine ⟨C, hCM, fun ν => ⟨fun hν => ?_, fun hν => ?_⟩⟩
  · have hνM := hM.mem_trans hν hCM
    exact ⟨hνM, (hC ν hνM).mp hν⟩
  · exact (hC ν hν.1).mpr hν.2


end TuringJump.Models.CodedCohen
