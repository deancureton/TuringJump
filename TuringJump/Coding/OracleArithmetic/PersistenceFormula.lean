module

public import TuringJump.Coding.OracleArithmetic.IdealFormula
public import TuringJump.Coding.Persistent.PresentationCriterion

/-! An actual finite formula for the numerical extension criterion, with all
families read from the common oracle R ⊕ (A ⊕ Z). -/
@[expose] public section
namespace TuringJump.Coding.OracleArithmetic

noncomputable def inputJumpIndex (p : ℕ × ℕ) : ℕ :=
  liftTowerIndex (towerFamilyJumpIndex p)

theorem primrec_inputJumpIndex : Primrec inputJumpIndex :=
  primrec_liftTowerIndex.comp primrec_towerFamilyJumpIndex

@[simp] theorem familyNames_left (R S : Set ℕ) (e : ℕ) :
    familyNames (setJoin R S) liftLeftIndex e = indexedDegreeFamily R e := by
  funext i
  simp [familyNames,indexedSet_componentIndex]

@[simp] theorem familyNames_input (R A Z : Set ℕ) (e : ℕ) :
    familyNames (setJoin R (setJoin A Z)) liftInputIndex e = indexedDegreeFamily A e := by
  funext i
  simp [familyNames,indexedSet_componentIndex]

@[simp] theorem familyNames_tower (R A Z : Set ℕ) (e : ℕ) :
    familyNames (setJoin R (setJoin A Z)) liftTowerIndex e = indexedDegreeFamily Z e := by
  funext i
  simp [familyNames,indexedSet_componentIndex]

noncomputable def extensionInputFormula (u e : ProgramTerm α) : ProgramFormula α :=
  Formula.conj (totalIndexFormula (inputIndexTerm e))
    (Formula.conj (idealFamilyFormula primrec_liftInputIndex primrec_inputJumpIndex e)
      (rangeFamilyFormula primrec_liftLeftIndex primrec_liftInputIndex u e))

noncomputable def extensionOutputFormula (u w e k : ProgramTerm α) : ProgramFormula α :=
  Formula.conj (totalIndexFormula (towerIndexTerm k))
    (Formula.conj (automorphismFamilyFormula primrec_liftInputIndex primrec_liftTowerIndex e k)
      (extendsFamilyFormula primrec_liftLeftIndex primrec_liftLeftIndex
        primrec_liftInputIndex primrec_liftTowerIndex u w e k))

noncomputable def extensionCriterionFormula (u w : ProgramTerm α) : ProgramFormula α :=
  .all (.imp (extensionInputFormula (u.rename some) (.var none))
    (Formula.ex (extensionOutputFormula ((u.rename some).rename some)
      ((w.rename some).rename some) (.var (some none)) (.var none))))

 theorem eval_extensionInputFormula (R A Z : Set ℕ) (hTower : IsJumpTower A Z)
    (v : α → ℕ) (u e : ProgramTerm α)
    (hu : TotalBinary R (u.eval (PrimitiveCode.eval (characteristic (setJoin R (setJoin A Z))))
      (characteristic (setJoin R (setJoin A Z))) v)) :
    (extensionInputFormula u e).eval (PrimitiveCode.eval (characteristic (setJoin R (setJoin A Z))))
      (characteristic (setJoin R (setJoin A Z))) v ↔
    TotalBinary A (e.eval (PrimitiveCode.eval (characteristic (setJoin R (setJoin A Z))))
      (characteristic (setJoin R (setJoin A Z))) v) ∧
    ClassicalDegree.DegreeFamilyJumpIdealData
      (indexedDegreeFamily A (e.eval (PrimitiveCode.eval (characteristic (setJoin R (setJoin A Z))))
        (characteristic (setJoin R (setJoin A Z))) v)) ∧
    ClassicalDegree.DegreeFamilyContains
      (indexedDegreeFamily R (u.eval (PrimitiveCode.eval (characteristic (setJoin R (setJoin A Z))))
        (characteristic (setJoin R (setJoin A Z))) v))
      (indexedDegreeFamily A (e.eval (PrimitiveCode.eval (characteristic (setJoin R (setJoin A Z))))
        (characteristic (setJoin R (setJoin A Z))) v)) := by
  let B := setJoin R (setJoin A Z)
  let en := e.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v
  have htotal : (totalIndexFormula (inputIndexTerm e)).eval
      (PrimitiveCode.eval (characteristic B)) (characteristic B) v ↔ TotalBinary A en := by
    simp [eval_totalIndexFormula,inputIndexTerm,B,en]
  simp only [extensionInputFormula,Formula.eval_conj]
  rw [htotal]
  by_cases he : TotalBinary A en
  · have hi (i : ℕ) : TotalBinary B (liftInputIndex (componentIndex (en,i))) := by
      simpa [B] using totalBinary_componentIndex A en i he
    have hj (i : ℕ) : TotalBinary B (inputJumpIndex (en,i)) := by
      simpa [B,inputJumpIndex] using totalBinary_towerFamilyJumpIndex hTower en i he
    have hs (i : ℕ) : indexedSet B (inputJumpIndex (en,i)) =
        setJump (familyNames B liftInputIndex en i) := by
      simp only [B,inputJumpIndex,indexedSet_liftTowerIndex,familyNames_input]
      exact indexedSet_towerFamilyJumpIndex hTower en i he
    have hr (i : ℕ) : TotalBinary B (liftLeftIndex (componentIndex
        (u.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v,i))) := by
      simpa [B] using totalBinary_componentIndex R _ i hu
    rw [eval_idealFamilyFormula _ _ B v e hi hj hs,
      eval_rangeFamilyFormula _ _ B v u e hr hi]
    simp only [en,B,familyNames_input,familyNames_left,ClassicalDegree.DegreeFamilyContains,
      ClassicalDegree.ofSet_eq_iff]
  · simp only [show ¬ TotalBinary A (e.eval (PrimitiveCode.eval (characteristic (setJoin R (setJoin A Z))))
        (characteristic (setJoin R (setJoin A Z))) v) from he,he,false_and]

theorem eval_extensionOutputFormula (R A Z : Set ℕ)
    (v : α → ℕ) (u w e k : ProgramTerm α)
    (hu : TotalBinary R (u.eval (PrimitiveCode.eval (characteristic (setJoin R (setJoin A Z)))) (characteristic (setJoin R (setJoin A Z))) v)) (hw : TotalBinary R (w.eval (PrimitiveCode.eval (characteristic (setJoin R (setJoin A Z)))) (characteristic (setJoin R (setJoin A Z))) v))
    (he : TotalBinary A (e.eval (PrimitiveCode.eval (characteristic (setJoin R (setJoin A Z)))) (characteristic (setJoin R (setJoin A Z))) v)) :
    (extensionOutputFormula u w e k).eval
      (PrimitiveCode.eval (characteristic (setJoin R (setJoin A Z))))
      (characteristic (setJoin R (setJoin A Z))) v ↔
    TotalBinary Z (k.eval (PrimitiveCode.eval (characteristic (setJoin R (setJoin A Z)))) (characteristic (setJoin R (setJoin A Z))) v) ∧
    ClassicalDegree.DegreeFamilyAutomorphismData
      (indexedDegreeFamily A (e.eval (PrimitiveCode.eval (characteristic (setJoin R (setJoin A Z)))) (characteristic (setJoin R (setJoin A Z))) v)) (indexedDegreeFamily Z (k.eval (PrimitiveCode.eval (characteristic (setJoin R (setJoin A Z)))) (characteristic (setJoin R (setJoin A Z))) v)) ∧
    ClassicalDegree.DegreeFamilyExtends
      (indexedDegreeFamily R (u.eval (PrimitiveCode.eval (characteristic (setJoin R (setJoin A Z)))) (characteristic (setJoin R (setJoin A Z))) v)) (indexedDegreeFamily R (w.eval (PrimitiveCode.eval (characteristic (setJoin R (setJoin A Z)))) (characteristic (setJoin R (setJoin A Z))) v))
      (indexedDegreeFamily A (e.eval (PrimitiveCode.eval (characteristic (setJoin R (setJoin A Z)))) (characteristic (setJoin R (setJoin A Z))) v)) (indexedDegreeFamily Z (k.eval (PrimitiveCode.eval (characteristic (setJoin R (setJoin A Z)))) (characteristic (setJoin R (setJoin A Z))) v)) := by
  let B := setJoin R (setJoin A Z)
  let kn := k.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v
  have htotal : (totalIndexFormula (towerIndexTerm k)).eval
      (PrimitiveCode.eval (characteristic B)) (characteristic B) v ↔ TotalBinary Z kn := by
    simp [eval_totalIndexFormula,towerIndexTerm,B,kn]
  simp only [extensionOutputFormula,Formula.eval_conj]
  rw [htotal]
  by_cases hk : TotalBinary Z kn
  · have hi (i : ℕ) : TotalBinary B (liftInputIndex (componentIndex
        (e.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v,i))) := by
      simpa [B] using totalBinary_componentIndex A _ i he
    have ht (i : ℕ) : TotalBinary B (liftTowerIndex (componentIndex (kn,i))) := by
      simpa [B] using totalBinary_componentIndex Z kn i hk
    have hr (i : ℕ) : TotalBinary B (liftLeftIndex (componentIndex
        (u.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v,i))) := by
      simpa [B] using totalBinary_componentIndex R _ i hu
    have hs (i : ℕ) : TotalBinary B (liftLeftIndex (componentIndex
        (w.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v,i))) := by
      simpa [B] using totalBinary_componentIndex R _ i hw
    rw [eval_automorphismFamilyFormula _ _ B v e k hi ht,
      eval_extendsFamilyFormula _ _ _ _ B v u w e k hr hs hi ht]
    simp only [kn,B,familyNames_input,familyNames_left,familyNames_tower]
  · simp only [show ¬ TotalBinary Z (k.eval (PrimitiveCode.eval (characteristic (setJoin R (setJoin A Z)))) (characteristic (setJoin R (setJoin A Z))) v) from hk,hk,false_and]

theorem eval_extensionCriterionFormula (R A Z : Set ℕ) (hTower : IsJumpTower A Z)
    (v : α → ℕ) (u w : ProgramTerm α)
    (hu : TotalBinary R (u.eval (PrimitiveCode.eval (characteristic (setJoin R (setJoin A Z)))) (characteristic (setJoin R (setJoin A Z))) v)) (hw : TotalBinary R (w.eval (PrimitiveCode.eval (characteristic (setJoin R (setJoin A Z)))) (characteristic (setJoin R (setJoin A Z))) v)) :
    (extensionCriterionFormula u w).eval
      (PrimitiveCode.eval (characteristic (setJoin R (setJoin A Z))))
      (characteristic (setJoin R (setJoin A Z))) v ↔
    ClassicalDegree.JumpTowerExtensionCriterion
      (indexedDegreeFamily R (u.eval (PrimitiveCode.eval (characteristic (setJoin R (setJoin A Z)))) (characteristic (setJoin R (setJoin A Z))) v)) (indexedDegreeFamily R (w.eval (PrimitiveCode.eval (characteristic (setJoin R (setJoin A Z)))) (characteristic (setJoin R (setJoin A Z))) v)) A Z := by
  let B := setJoin R (setJoin A Z)
  simp only [extensionCriterionFormula,Formula.eval,Formula.eval_ex,
    ClassicalDegree.JumpTowerExtensionCriterion]
  apply forall_congr'
  intro e
  have hu' : TotalBinary R ((u.rename some).eval (PrimitiveCode.eval (characteristic B))
      (characteristic B) (Formula.extend e v)) := by
    simpa [Term.eval,Formula.extend,Function.comp_def] using hu
  rw [eval_extensionInputFormula R A Z hTower (Formula.extend e v) (u.rename some) (.var none) hu']
  simp only [Term.eval_rename,Term.eval,Function.comp_def,Formula.extend,Option.elim_none,Option.elim_some,
    and_imp]
  apply imp_congr_right
  intro he
  apply imp_congr_right
  intro hData
  apply imp_congr_right
  intro hContains
  apply exists_congr
  intro k
  have hu'' : TotalBinary R (((u.rename some).rename some).eval
      (PrimitiveCode.eval (characteristic B)) (characteristic B) (Formula.extend k (Formula.extend e v))) := by
    simpa [Term.eval,Formula.extend,Function.comp_def] using hu
  have hw'' : TotalBinary R (((w.rename some).rename some).eval
      (PrimitiveCode.eval (characteristic B)) (characteristic B) (Formula.extend k (Formula.extend e v))) := by
    simpa [Term.eval,Formula.extend,Function.comp_def] using hw
  have he' : TotalBinary A ((Term.var (some none) : ProgramTerm (Option (Option α))).eval
      (PrimitiveCode.eval (characteristic B)) (characteristic B) (Formula.extend k (Formula.extend e v))) := he
  simpa [Term.eval,Formula.extend,Function.comp_def] using
    eval_extensionOutputFormula R A Z (Formula.extend k (Formula.extend e v))
      ((u.rename some).rename some) ((w.rename some).rename some)
      (.var (some none)) (.var none) hu'' hw'' he'

end TuringJump.Coding.OracleArithmetic
