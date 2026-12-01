module

public import TuringJump.Models.Degrees.Objects
public import TuringJump.Models.Collapse.Formula

/-! The original ambient degree object collapses to exactly the native domain
of the same elementary hull. No full ambient degree coverage is asserted. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.SetDegreeObjects
open FirstOrder FirstOrder.Language Coding.AbstractDegreeObjects
open Coding.MembershipSyntax


variable {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)

/-- The literal statement is retained by the same collapse. -/
theorem collapse_allDegreeObjectsFormula (hw : omega ∈ S)
    (D : S) (hD : D.val.value = allDegreeObjects) :
    (allDegreeObjectsFormula (0 : Fin 2) 1).Realize
      ![collapseElementEquiv e ⟨omega,hw⟩,collapseElementEquiv e D] := by
  have hh := (collapseElement_map_formula e (allDegreeObjectsFormula (0 : Fin 2) 1)
    (![⟨omega,hw⟩,D] : Fin 2 → S)).mp
      ((allDegreeObjectsFormula_ambient _ _ _ rfl).mpr hD)
  convert hh using 1
  funext i; fin_cases i <;> rfl

/-- Exact recognition already in the original enumerated hull. -/
theorem enumerated_allDegreeObjectsFormula (hw : omega ∈ S)
    (D : S) (hD : D.val.value = allDegreeObjects) :
    letI := natMembershipStructure (natRelation e)
    (allDegreeObjectsFormula (0 : Fin 2) 1).Realize ![omegaIndex e hw,e.symm D] := by
  let := natMembershipStructure (natRelation e)
  apply (enumerated_realize_formula e _ _).mpr
  apply (allDegreeObjectsFormula_ambient _ _ _ ?_).mpr
  · simpa only [Matrix.cons_val_one,Matrix.cons_val_zero,e.apply_symm_apply] using hD
  · simp only [Matrix.cons_val_zero,enumeration_omegaIndex]

/-- These arithmetic witnesses are constructed by elementarity of the original hull. -/
noncomputable def arithmeticIndices (hn : ∀ n, finiteOrdinal n ∈ S) (hw : omega ∈ S) :
    letI := natMembershipStructure (natRelation e)
    {p : ℕ × ℕ // (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize
      ![omegaIndex e hw,zeroIndex e hn,p.1,p.2]} := by
  let := natMembershipStructure (natRelation e)
  apply Classical.choice
  obtain ⟨a,m,ham⟩ := elementary_exists_arithmeticGraphs S hw (hn 0)
  refine ⟨⟨(e.symm a,e.symm m),?_⟩⟩
  apply (enumerated_realize_formula e _ _).mpr
  have hh := (S.subtype.map_formula (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3)
    ![⟨omega,hw⟩,⟨finiteOrdinal 0,hn 0⟩,a,m]).mpr ham
  have hv : (fun i : Fin 4 => (e (![omegaIndex e hw,zeroIndex e hn,e.symm a,e.symm m] i)).val) =
      S.subtype ∘ ![⟨omega,hw⟩,⟨finiteOrdinal 0,hn 0⟩,a,m] := by
    funext i
    fin_cases i <;> simp [zeroIndex,enumeration_omegaIndex,enumeration_numeralIndex]
  rw [hv]
  exact hh

noncomputable def nativeClass (hn : ∀ n, finiteOrdinal n ∈ S) (hw : omega ∈ S) (X : ℕ) : ℕ := by
  let := natMembershipStructure (natRelation e)
  exact Coding.AbstractDegreeObjects.degreeObject (natRelation e) (fun _ => Iff.rfl)
    (nat_model_membershipTheory e) (enumerated_standardOmegaWitness e hn hw)
    (arithmeticIndices e hn hw).property X

/-- No class is missing and no extra class enters the reflected domain. -/
theorem mem_reflected_domain (hn : ∀ n, finiteOrdinal n ∈ S) (hw : omega ∈ S)
    (D : S) (hD : D.val.value = allDegreeObjects) (d : ℕ) :
    natRelation e d (e.symm D) ↔ ∃ X,
      modelReal (natRelation e) (omegaIndex e hw) X ∧ d = nativeClass e hn hw X := by
  let := natMembershipStructure (natRelation e)
  exact ((allDegreeObjectsFormula_model (natRelation e) (fun _ => Iff.rfl)
    (nat_model_membershipTheory e) (enumerated_standardOmegaWitness e hn hw)
    (natRelation_extensional e) (arithmeticIndices e hn hw).property
    (0 : Fin 2) 1 ![omegaIndex e hw,e.symm D] rfl).mp
      (enumerated_allDegreeObjectsFormula e hw D hD)) d


end TuringJump.Models.SetDegreeObjects
