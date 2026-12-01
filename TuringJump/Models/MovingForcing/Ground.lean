module

public import TuringJump.Models.SetForcing.Ground
public import TuringJump.Models.MovingForcing.LogicalDense
public import TuringJump.Models.Arithmetic.GraphSeeds

/-! Actual logical grounds for arbitrary original posets that move through the
hull. A separate countable old context is fixed; the poset need not belong to it. -/

@[expose] public section
namespace TuringJump.Models.SetForcing
open FirstOrder
variable {P : ZFSet} [Preorder (CodedCondition P)]

theorem movingLogicalGroundProperties_of_hull
    (f : ℕ → ZFSet → ZFSet → ZFSet) (hfPair : ∀ a b, f 0 a b = ZFSet.pair a b) :
    letI := membershipExpansionStructure (logicalClausePredicates (P := P)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T) (A : ZFSet) (_hAt : A.IsTransitive)
      (_hOld : ∀ x ∈ A, SetUniverse.mk x ∈ expandedMembershipReduct T)
      (_hAS : SetUniverse.mk A ∈ expandedMembershipReduct T)
      (_hn : ∀ n, finiteOrdinal n ∈ expandedMembershipReduct T)
      (_hw : omega ∈ expandedMembershipReduct T)
      (hPS : SetUniverse.mk P ∈ expandedMembershipReduct T)
      (_hOS : SetUniverse.mk (forcingOrderTable (P := P)) ∈ expandedMembershipReduct T)
      (_hf : ∀ k (a b : expandedMembershipReduct T),
        SetUniverse.mk (logicalHullFunctions (P := P) k a.val.value b.val.value) ∈ expandedMembershipReduct T),
      let Pcode : expandedMembershipReduct T := ⟨⟨P⟩,hPS⟩
      letI := movingConditionPreorder e Pcode
      FixedLogicalGroundProperties (P := collapseElement e Pcode) (transitiveModelSet e) A := by
  classical
  let := membershipExpansionStructure (logicalClausePredicates (P := P)) f
  intro T e A hAt hOld hAS hn hw hPS hOS hf
  let S := expandedMembershipReduct T
  let Pcode : S := ⟨⟨P⟩,hPS⟩
  let Ocode : S := ⟨⟨forcingOrderTable (P := P)⟩,hOS⟩
  let := movingConditionPreorder e Pcode
  let M := transitiveModelSet e
  have ht := transitiveModelSet_transitive e
  have hfixA := collapseElement_fixed_transitiveSet e hAt hOld hAS
  have hAM : A ∈ M := mem_transitiveModelSet_of_fixed e ⟨⟨A⟩,hAS⟩ hfixA
  have hASub : A ⊆ M := fun x hx => mem_transitiveModelSet_of_fixed e ⟨⟨x⟩,hOld x hx⟩
    (collapseElement_fixed_of_transitive e hAt hOld _ hx)
  have himage (X : S) : collapseElement e X ∈ M :=
    (mem_collapseRange _ _).mpr ⟨e.symm X,rfl⟩
  have hlift (x : ZFSet) (hx : x ∈ M) : ∃ X : S, collapseElement e X = x := by
    obtain ⟨i,hi⟩ := (mem_collapseRange _ _).mp hx
    exact ⟨e i,by simpa only [collapseElement,e.symm_apply_apply,modelCollapse] using hi⟩
  have hOrder : forcingOrderTable (P := collapseElement e Pcode) ∈ M := by
    have h := himage Ocode
    rwa [collapseElement_movingOrderTable e Pcode Ocode rfl] at h
  refine ⟨transitiveModelSet_countable e,ht,transitiveModelStructure_model e,hAM,hASub,
    ?_,?_,himage Pcode,hOrder,?_,?_,?_,?_,?_⟩
  · exact (modelCollapse_omegaIndex e hn hw) ▸
      (mem_collapseRange _ _).mpr ⟨omegaIndex e hw,rfl⟩
  · intro n
    have hi := himage ⟨finiteOrdinal n,hn n⟩
    have he := modelCollapse_numeralIndex e hn n
    change collapseElement e ⟨finiteOrdinal n,hn n⟩ = (finiteOrdinal n).value at he
    exact he ▸ hi
  · intro top htop x hx
    exact transitiveModelSet_name_closed e (hf 1) (hf 2) (hf 3) top x htop hx
  · intro σ hσ τ hτ
    obtain ⟨X,hX⟩ := hlift σ hσ
    obtain ⟨Y,hY⟩ := hlift τ hτ
    let D : S := ⟨⟨EqDecision (P := P) X.val.value Y.val.value⟩,hf 4 X Y⟩
    have hi := himage D
    have he := expansion_EqDecision_moving_collapse (logicalClausePredicates (P := P)) f
      T e Pcode Ocode rfl logicalClausePredicates_zero logicalClausePredicates_one X Y D rfl
    rw [he,hX,hY] at hi
    exact hi
  · intro σ hσ τ hτ p
    obtain ⟨X,hX⟩ := hlift σ hσ
    obtain ⟨Y,hY⟩ := hlift τ hτ
    let q := (movingConditionEquiv e Pcode).symm p
    let qt := hullConditionElement q
    let t : S := ⟨⟨ZFSet.pair X.val.value Y.val.value⟩,elementary_pair_mem S X Y⟩
    have hD : SetUniverse.mk (memWitnessDense q.val X.val.value Y.val.value) ∈ S := by
      simpa only [qt,hullConditionElement_value,t,logicalHullFunctions_witness] using hf 5 qt t
    let D : S := ⟨⟨memWitnessDense q.val X.val.value Y.val.value⟩,hD⟩
    have hi := himage D
    have he := expansion_memWitnessDense_moving_collapse (logicalClausePredicates (P := P)) f
      T e Pcode Ocode rfl logicalClausePredicates_zero logicalClausePredicates_one X Y q D rfl
    rw [he,hX,hY,Equiv.apply_symm_apply] at hi
    exact hi
  · intro n φ v hv
    let V : Fin n → S := fun i => (hlift (v i) (hv i)).choose
    have hV : (fun i => collapseElement e (V i)) = v := funext fun i => (hlift _ (hv i)).choose_spec
    let c := CodedCohen.valuationCodeHull S hn V
    let d : S := ⟨finiteOrdinal 0,hn 0⟩
    have hD : SetUniverse.mk (logicalDecision (P := P) Set.univ φ (fun i => (V i).val.value)) ∈ S := by
      simpa only [c,CodedCohen.valuationCodeHull_value,d,logicalHullFunctions_decision] using
        hf (Encodable.encode (false,(⟨n,φ⟩ : Σ n, CodedCohen.Formula n)) + 6) c d
    let D : S := ⟨⟨logicalDecision (P := P) Set.univ φ (fun i => (V i).val.value)⟩,hD⟩
    have hi := himage D
    rw [collapseElement_logicalDecision_moving f hfPair T e hn hPS hOS φ V D rfl,hV] at hi
    exact hi
  · intro n φ v hv p
    let V : Fin n → S := fun i => (hlift (v i) (hv i)).choose
    have hV : (fun i => collapseElement e (V i)) = v := funext fun i => (hlift _ (hv i)).choose_spec
    let c := CodedCohen.valuationCodeHull S hn V
    let q := (movingConditionEquiv e Pcode).symm p
    let qt := hullConditionElement q
    have hD : SetUniverse.mk (allCounterexampleDense Set.univ φ (fun i => (V i).val.value) q.val) ∈ S := by
      simpa only [c,CodedCohen.valuationCodeHull_value,qt,hullConditionElement_value,
        logicalHullFunctions_counterexample] using
        hf (Encodable.encode (true,(⟨n+1,φ⟩ : Σ n, CodedCohen.Formula n)) + 6) c qt
    let D : S := ⟨⟨allCounterexampleDense Set.univ φ (fun i => (V i).val.value) q.val⟩,hD⟩
    have hi := himage D
    rw [collapseElement_allCounterexampleDense_moving f hfPair T e hn hPS hOS φ V q D rfl,
      hV,Equiv.apply_symm_apply] at hi
    exact hi


end TuringJump.Models.SetForcing
