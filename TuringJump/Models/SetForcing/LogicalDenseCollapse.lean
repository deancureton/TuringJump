module

public import TuringJump.Models.SetForcing.LogicalCollapse
public import TuringJump.Models.SetForcing.LogicalWitness
public import TuringJump.Models.SetForcing.LogicalDense

/-! Original logical dense-code equalities for an arbitrary original old
set-coded preorder in the same actual expanded hull and transitive collapse. -/

@[expose] public section
namespace TuringJump.Models.SetForcing
open FirstOrder

variable {P : ZFSet} [Preorder (CodedCondition P)]

theorem logicalDecision_expandedHull_eq (f : ℕ → ZFSet → ZFSet → ZFSet)
    (hfPair : ∀ a b, f 0 a b = ZFSet.pair a b) :
    letI := membershipExpansionStructure (logicalClausePredicates (P := P)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T)
      (_hn : ∀ n, finiteOrdinal n ∈ expandedMembershipReduct T)
      (A : ZFSet) (_hA : A.IsTransitive)
      (_hS : ∀ x ∈ A, SetUniverse.mk x ∈ expandedMembershipReduct T)
      (_hP : P ∈ A)
      (_hO : SetUniverse.mk (forcingOrderTable (P := P)) ∈ expandedMembershipReduct T)
      {n} (φ : CodedCohen.Formula n) (v : Fin n → expandedMembershipReduct T),
      (logicalDecision (P := P)) Set.univ φ (fun i => (v i).val.value) =
        (logicalDecision (P := P)) {x | x ∈ transitiveModelSet e} φ (fun i => collapseElement e (v i)) := by
  let := membershipExpansionStructure (logicalClausePredicates (P := P)) f
  intro T e hn A hA hS hP hO n φ v
  apply ZFSet.ext
  intro x
  by_cases hx : x ∈ P
  · let q : CodedCondition P := ⟨x,hx⟩
    change q.val ∈ _ ↔ q.val ∈ _
    rw [mem_logicalDecision,mem_logicalDecision]
    exact or_congr
      (logicalForcing_expandedHull_collapse f hfPair T e hn A hA hS hP hO φ v q)
      (logicalForcing_expandedHull_collapse f hfPair T e hn A hA hS hP hO (.neg φ) v q)
  · exact iff_of_false (fun h => hx ((logicalDecision_subset (P := P)) _ _ _ h))
      (fun h => hx ((logicalDecision_subset (P := P)) _ _ _ h))

theorem allCounterexampleDense_expandedHull_eq (f : ℕ → ZFSet → ZFSet → ZFSet)
    (hfPair : ∀ a b, f 0 a b = ZFSet.pair a b) :
    letI := membershipExpansionStructure (logicalClausePredicates (P := P)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T)
      (_hn : ∀ n, finiteOrdinal n ∈ expandedMembershipReduct T)
      (A : ZFSet) (_hA : A.IsTransitive)
      (_hS : ∀ x ∈ A, SetUniverse.mk x ∈ expandedMembershipReduct T)
      (_hP : P ∈ A)
      (_hO : SetUniverse.mk (forcingOrderTable (P := P)) ∈ expandedMembershipReduct T)
      {n} (φ : CodedCohen.Formula (n+1)) (v : Fin n → expandedMembershipReduct T)
      (p : CodedCondition P),
      (allCounterexampleDense (P := P)) Set.univ φ (fun i => (v i).val.value) p =
        (allCounterexampleDense (P := P)) {x | x ∈ transitiveModelSet e} φ
          (fun i => collapseElement e (v i)) p := by
  let := membershipExpansionStructure (logicalClausePredicates (P := P)) f
  intro T e hn A hA hS hP hO n φ v p
  have himage (X : expandedMembershipReduct T) : collapseElement e X ∈ transitiveModelSet e :=
    (mem_collapseRange _ _).mpr ⟨e.symm X,rfl⟩
  apply ZFSet.ext
  intro x
  by_cases hx : x ∈ P
  · let q : CodedCondition P := ⟨x,hx⟩
    change q.val ∈ _ ↔ q.val ∈ _
    rw [mem_allCounterexampleDense,mem_allCounterexampleDense]
    apply or_congr Iff.rfl
    simp only [Set.mem_univ,true_and]
    rw [hull_forcesWitness_iff f hfPair T hn (fun p => (fixedConditionHull hA hS hP p).property) q (.neg φ) v]
    constructor
    · rintro ⟨X,hforce⟩
      refine ⟨collapseElement e X,himage X,?_⟩
      have hf := (logicalForcing_expandedHull_collapse f hfPair T e hn A hA hS hP hO
        (.neg φ) (Fin.snoc v X) q).mp
          (by simpa only [← Function.comp_def,Fin.comp_snoc] using hforce)
      simpa only [← Function.comp_def,Fin.comp_snoc] using hf
    · rintro ⟨y,hy,hforce⟩
      obtain ⟨i,hi⟩ := (mem_collapseRange _ _).mp hy
      let X := e i
      have hX : collapseElement e X = y := by
        simpa only [X,collapseElement,e.symm_apply_apply,modelCollapse] using hi
      refine ⟨X,?_⟩
      have hf : Forces {x | x ∈ transitiveModelSet e} (.neg φ)
          (collapseElement e ∘ Fin.snoc v X) q := by
        simpa only [← Function.comp_def,Fin.comp_snoc,hX] using hforce
      have hf' := (logicalForcing_expandedHull_collapse f hfPair T e hn A hA hS hP hO
        (.neg φ) (Fin.snoc v X) q).mpr hf
      simpa only [← Function.comp_def,Fin.comp_snoc] using hf'
  · exact iff_of_false (fun h => hx ((allCounterexampleDense_subset (P := P)) _ _ _ _ h))
      (fun h => hx ((allCounterexampleDense_subset (P := P)) _ _ _ _ h))

end TuringJump.Models.SetForcing
