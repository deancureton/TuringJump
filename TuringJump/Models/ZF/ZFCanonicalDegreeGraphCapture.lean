module

public import TuringJump.Models.ZF.DegreeGraphCapture
public import TuringJump.Models.ZF.OracleComputabilityClosure

/-! Actual ZF computational closure and intrinsic equivalence semantics capture
the entire original persistent canonical graph and full ambient degree classes. -/

@[expose] public section
namespace TuringJump.Models.ZFCanonicalDegreeGraphCapture
open FirstOrder FirstOrder.Language Coding.AbstractDegreeObjects
open ZFOracleComputabilityClosure

/-- The computational and family-retention obligations are realized from the
original ZF hypotheses. This intermediate assembly theorem exposes the finite
equivalence bridge discharged by the final ZF theorem below. -/
theorem canonicalDegreeMapGraph_mem_of_equivalenceSemantics {M : ZFSet}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hw : omega.value ∈ M) {I : Order.Ideal ClassicalDegree}
    (hI : (I : Set ClassicalDegree).Countable) (rho : I ≃o I)
    (hp : ClassicalDegree.Persistent rho) (hz : ClassicalDegree.jump ⊥ ∈ I)
    (B : Set ℕ) (hB : realSet B ∈ M) (U : ℕ → Set ℕ)
    (hU : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (U p.1) p.2))
    (hRange : Set.range (fun n => ClassicalDegree.ofSet (U n)) = (I : Set ClassicalDegree))
    (hEquiv : ∀ {α : Type} (X Y : α) (v : α → membershipSetStructure M),
      (intrinsicEquivalenceFormula X Y).Realize v ↔
        SetEquivalent (setTrace (v X).val.value) (setTrace (v Y).val.value)) :
    canonicalDegreeMapGraph hI rho ∈ M := by
  obtain ⟨r,V,hV,hGraph⟩ :=
    ZFDegreeGraphCapture.exists_arithmetic_canonicalGraphPresentation hI rho hp hz B U hU hRange
  rw [hGraph]
  exact ZFDegreeGraphCapture.pairedClassRange_mem_of_equivalenceSemantics hM hZF hw U V
    (familyGraph_mem hM hZF hw B hB U hU)
    (familyGraph_mem_finiteJump hM hZF hw B hB r V hV)
    (fun A hA X hXA => reducible_realSet_mem hM hZF hw A hA X hXA) hEquiv

/-- Full ambient classes, with actual downward closure below the original real.
This intermediate theorem exposes the semantics of the fixed finite formula. -/
theorem degreeClass_mem_of_equivalenceSemantics {M : ZFSet}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hw : omega.value ∈ M) (A : Set ℕ) (hA : realSet A ∈ M)
    (hEquiv : ∀ {α : Type} (X Y : α) (v : α → membershipSetStructure M),
      (intrinsicEquivalenceFormula X Y).Realize v ↔
        SetEquivalent (setTrace (v X).val.value) (setTrace (v Y).val.value)) :
    SetDegreeObjects.degreeClass A ∈ M :=
  ZFDegreeGraphCapture.degreeClass_mem_of_equivalenceSemantics hM hZF hw A hA
    (reducible_realSet_mem hM hZF hw A hA) hEquiv

/-- Exact full ambient degree-object semantics, with downward closure derived
from original ZF rather than supplied as a model property. -/
theorem degreeObjectFormula_iff_of_equivalenceSemantics {M : ZFSet}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hw : omega.value ∈ M) {α : Type} (W X d : α)
    (v : α → membershipSetStructure M) (hW : (v W).val.value = omega.value)
    (hEquiv : ∀ {β : Type} (x y : β) (w : β → membershipSetStructure M),
      (intrinsicEquivalenceFormula x y).Realize w ↔
        SetEquivalent (setTrace (w x).val.value) (setTrace (w y).val.value)) :
    (degreeObjectFormula W X d).Realize v ↔
      (v d).val.value = SetDegreeObjects.degreeClass (setTrace (v X).val.value) :=
  ZFDegreeGraphCapture.degreeObjectFormula_actual_of_equivalenceSemantics hM W X d v hW
    (reducible_realSet_mem hM hZF hw _ (ZFSetClosure.trace_mem hM hZF hw (v X).property))
    hEquiv

/-- The entire original canonical graph belongs to any original transitive ZF
model containing omega and one jointly computing presentation oracle. -/
theorem canonicalDegreeMapGraph_mem_zf {M : ZFSet}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hw : omega.value ∈ M) {I : Order.Ideal ClassicalDegree}
    (hI : (I : Set ClassicalDegree).Countable) (rho : I ≃o I)
    (hp : ClassicalDegree.Persistent rho) (hz : ClassicalDegree.jump ⊥ ∈ I)
    (B : Set ℕ) (hB : realSet B ∈ M) (U : ℕ → Set ℕ)
    (hU : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (U p.1) p.2))
    (hRange : Set.range (fun n => ClassicalDegree.ofSet (U n)) = (I : Set ClassicalDegree)) :
    canonicalDegreeMapGraph hI rho ∈ M :=
  canonicalDegreeMapGraph_mem_of_equivalenceSemantics hM hZF hw hI rho hp hz B hB U hU
    hRange (ZFOracleComputabilitySemantics.intrinsicEquivalenceFormula_iff hM hZF hw)

/-- ZF constructs the full ambient degree class of each retained original real. -/
theorem degreeClass_mem_zf {M : ZFSet}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hw : omega.value ∈ M) (A : Set ℕ) (hA : realSet A ∈ M) :
    SetDegreeObjects.degreeClass A ∈ M :=
  degreeClass_mem_of_equivalenceSemantics hM hZF hw A hA
    (ZFOracleComputabilitySemantics.intrinsicEquivalenceFormula_iff hM hZF hw)

/-- The fixed finite degree-object formula recognizes exactly the full ambient
class, including when its retained input is an arbitrary set rather than a real. -/
theorem degreeObjectFormula_iff_zf {M : ZFSet}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hw : omega.value ∈ M) {α : Type} (W X d : α)
    (v : α → membershipSetStructure M) (hW : (v W).val.value = omega.value) :
    (degreeObjectFormula W X d).Realize v ↔
      (v d).val.value = SetDegreeObjects.degreeClass (setTrace (v X).val.value) :=
  degreeObjectFormula_iff_of_equivalenceSemantics hM hZF hw W X d v hW
    (ZFOracleComputabilitySemantics.intrinsicEquivalenceFormula_iff hM hZF hw)

end TuringJump.Models.ZFCanonicalDegreeGraphCapture
