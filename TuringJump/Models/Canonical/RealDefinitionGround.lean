module

public import TuringJump.Models.Canonical.HierarchyGround
public import TuringJump.Models.SetForcing.RealCollectionGround
public import TuringJump.Models.Collapse.SetOperations

/-! Closure functions for real-definition parameters and collapse of their
transitive seed. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.DefinabilityName.CanonicalCollapse
open FirstOrder FirstOrder.Language SetForcing

variable {P : ZFSet} [Preorder (CodedCondition P)]

/-- Actual collection/seed constructors and their original intermediate parts,
followed by every supplied additional concrete operator. -/
noncomputable def realDefinitionOperators (extra : ℕ → ZFSet → ZFSet → ZFSet) :
    ℕ → ZFSet → ZFSet → ZFSet
  | 0 => realCollectionNameHullFunctions (P := P) 0
  | 1 => realCollectionNameHullFunctions (P := P) 1
  | 2 => realCollectionNameHullFunctions (P := P) 2
  | 3 => realCollectionNameHullFunctions (P := P) 3
  | 4 => codedRealSeedName
  | 5 => ZFSet.pair
  | 6 => fun top R => R ∪ codedCheck top omega.value
  | 7 => fun top R => codedInsertName top (codedCheck top omega.value)
      (R ∪ codedCheck top omega.value)
  | k+8 => extra k

noncomputable def realDefinitionFunctions (extra : ℕ → ZFSet → ZFSet → ZFSet) :=
  movingZfcHullFunctions (P := P)
    (hierarchyGroundFunctions (P := P) (rankOperators (realDefinitionOperators (P := P) extra)))

/-- The nested rank/hierarchy/ZFC expansion contains the actual original extra
operators; in particular normalization index2 is at the literal symbol31. -/
theorem realDefinitionFunctions_operator (extra : ℕ → ZFSet → ZFSet → ZFSet) (k : ℕ) :
    realDefinitionFunctions (P := P) extra (8*k+15) = realDefinitionOperators (P := P) extra k := by
  rw [realDefinitionFunctions,show 8*k+15 = 4*(2*(k+1)+1)+3 by omega,
    movingZfcHullFunctions_extra,hierarchyGroundFunctions_odd,rankOperators]

theorem realDefinitionFunctions_normalization (extra : ℕ → ZFSet → ZFSet → ZFSet)
    (top : CodedCondition P) (tau : ZFSet) :
    realDefinitionFunctions (P := P) extra 31 top.val tau = positiveRealName top tau := by
  rw [show 31 = 8*2+15 from rfl,realDefinitionFunctions_operator]
  simp only [realDefinitionOperators,realCollectionNameHullFunctions,dite_eq_left top.mem]

/-- Retained original union and insertion parts construct the exact native
seed name. No original member coverage or value-only seed identity is assumed. -/
theorem collapseElement_realDefinitionSeed
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (hn : ∀ n, finiteOrdinal n ∈ S) (hw : omega ∈ S)
    (extra : ℕ → ZFSet → ZFSet → ZFSet)
    (hEx : ∀ k (a b : S), SetUniverse.mk
      (realDefinitionOperators (P := P) extra k a.val.value b.val.value) ∈ S)
    (top R Seed : S) (hSeed : Seed.val.value = codedRealSeedName top.val.value R.val.value) :
    collapseElement e Seed = codedRealSeedName (collapseElement e top) (collapseElement e R) := by
  have hcheck (a b : S) : SetUniverse.mk (codedCheck a.val.value b.val.value) ∈ S := by
    simpa only [realDefinitionOperators,realCollectionNameHullFunctions] using hEx 0 a b
  have huncheck (a b : S) : SetUniverse.mk (codedUncheck a.val.value b.val.value) ∈ S := by
    simpa only [realDefinitionOperators,realCollectionNameHullFunctions] using hEx 1 a b
  let W : S := ⟨⟨codedCheck top.val.value omega.value⟩,hcheck top ⟨omega,hw⟩⟩
  let U : S := ⟨⟨R.val.value ∪ W.val.value⟩,hEx 6 top R⟩
  let V : S := ⟨⟨codedInsertName top.val.value W.val.value U.val.value⟩,hEx 7 top R⟩
  have hW : collapseElement e W = codedCheck (collapseElement e top) omega.value := by
    have hh := collapseElement_check e hcheck huncheck top ⟨omega,hw⟩
    rw [collapseElement_omega e hn hw] at hh
    exact hh
  have hU := collapseElement_union e R W U rfl
  have hV := collapseElement_codedInsertName e top W U V rfl
  have hSeed' := collapseElement_codedInsertName e top R V Seed hSeed
  rw [hV,hU,hW] at hSeed'
  exact hSeed'


end TuringJump.Models.DefinabilityName.CanonicalCollapse
