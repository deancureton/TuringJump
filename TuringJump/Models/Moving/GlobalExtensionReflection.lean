module

public import TuringJump.Models.Degrees.GlobalExtension
public import TuringJump.Models.Collapse.FixedSubmodel

/-! Retain an actual failure of global extension through the same collapse.
Only the original countable graph context is fixed; the all-degrees object moves. -/

@[expose] public section
namespace TuringJump.Models.GlobalDegreeExtension
open FirstOrder FirstOrder.Language

/-- The ambient negative assertion remains the literal negative assertion on
its moved degree domain and the whole unchanged original graph. -/
theorem not_globalExtensionFormula_moving
    {I : Order.Ideal ClassicalDegree} (hI : (I : Set ClassicalDegree).Countable)
    (rho : I ≃o I)
    (hno : ¬ ∃ pi : ClassicalDegree ≃o ClassicalDegree,
      ∀ a : I, pi a.val = (rho a).val)
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    {A : ZFSet} (hAt : A.IsTransitive)
    (hOld : ∀ x ∈ A, SetUniverse.mk x ∈ S)
    (hGraph : canonicalDegreeMapGraph hI rho ∈ A)
    (D : S) (hD : D.val.value = SetDegreeObjects.allDegreeObjects) :
    ∃ hmem : SetUniverse.mk (canonicalDegreeMapGraph hI rho) ∈
      membershipSetStructure (transitiveModelSet e),
    (globalExtensionFormula (0 : Fin 2) 1).not.Realize
      ![collapseElementEquiv e D,⟨⟨canonicalDegreeMapGraph hI rho⟩,hmem⟩] := by
  let H : S := ⟨⟨canonicalDegreeMapGraph hI rho⟩,hOld _ hGraph⟩
  have hfix : collapseElement e H = canonicalDegreeMapGraph hI rho :=
    collapseElement_fixed_of_transitive e hAt hOld H hGraph
  have hmem : canonicalDegreeMapGraph hI rho ∈ transitiveModelSet e := by
    rw [← hfix]
    exact (collapseElementEquiv e H).property
  have hh := (collapseElement_map_formula e (globalExtensionFormula (0 : Fin 2) 1).not
    (![D,H] : Fin 2 → S)).mp (by
      have h := (not_globalExtensionFormula_ambient hI rho).mpr hno
      convert h using 1
      funext i
      fin_cases i
      · exact SetUniverse.ext hD
      · rfl)
  refine ⟨hmem,?_⟩
  convert hh using 1
  funext i
  fin_cases i
  · rfl
  · apply Subtype.ext
    exact SetUniverse.ext hfix.symm

end TuringJump.Models.GlobalDegreeExtension
