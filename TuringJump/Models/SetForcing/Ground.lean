module

public import TuringJump.Models.SetForcing.HullFunctions
public import TuringJump.Models.SetForcing.AtomicDenseCollapse
public import TuringJump.Models.SetForcing.LogicalDenseCollapse
public import TuringJump.Models.SetForcing.ModelLogicalTruth

/-! An actual logical ground for an arbitrary original old set-coded preorder.
The whole countable transitive old set is retained and fixed, not replaced by
an unspecified model with the desired forcing properties. -/

@[expose] public section
namespace TuringJump.Models.SetForcing
open FirstOrder
variable {P : ZFSet} [Preorder (CodedCondition P)]

noncomputable def operatorHullFunctions
    (extra : ℕ → ZFSet → ZFSet → ZFSet) (n : ℕ) : ZFSet → ZFSet → ZFSet :=
  if n % 2 = 0 then logicalHullFunctions (P := P) (n / 2) else extra (n / 2)

@[simp] theorem operatorHullFunctions_even (extra : ℕ → ZFSet → ZFSet → ZFSet)
    (k : ℕ) : operatorHullFunctions (P := P) extra (2*k) = logicalHullFunctions (P := P) k := by
  simp [operatorHullFunctions]

@[simp] theorem operatorHullFunctions_odd (extra : ℕ → ZFSet → ZFSet → ZFSet)
    (k : ℕ) : operatorHullFunctions (P := P) extra (2*k+1) = extra k := by
  simp [operatorHullFunctions,Nat.add_div]

theorem operatorHullFunctions_pair (extra : ℕ → ZFSet → ZFSet → ZFSet)
    (a b : ZFSet) : operatorHullFunctions (P := P) extra 0 a b = ZFSet.pair a b := rfl

/-- Native properties proved for the actual collapse constructed below. -/
def FixedLogicalGroundProperties (M A : ZFSet) : Prop :=
  {x : ZFSet | x ∈ M}.Countable ∧ M.IsTransitive ∧
  (membershipSetStructure M ⊨ membershipTheory) ∧ A ∈ M ∧ A ⊆ M ∧
  omega.value ∈ M ∧ (∀ n, (finiteOrdinal n).value ∈ M) ∧ P ∈ M ∧ forcingOrderTable (P := P) ∈ M ∧
  (∀ top ∈ M, ∀ x ∈ M, codedCheck top x ∈ M ∧ codedGenericName top x ∈ M) ∧
  (∀ σ ∈ M, ∀ τ ∈ M, EqDecision (P := P) σ τ ∈ M) ∧
  (∀ σ ∈ M, ∀ τ ∈ M, ∀ p : CodedCondition P, memWitnessDense p σ τ ∈ M) ∧
  (∀ {n} (φ : CodedCohen.Formula n) (v : Fin n → ZFSet), (∀ i, v i ∈ M) →
    logicalDecision (P := P) {x | x ∈ M} φ v ∈ M) ∧
  ∀ {n} (φ : CodedCohen.Formula (n+1)) (v : Fin n → ZFSet), (∀ i, v i ∈ M) →
    ∀ p : CodedCondition P, allCounterexampleDense {x | x ∈ M} φ v p ∈ M

/-- Native ground properties of the same actual expanded hull/collapse.
Countability, full theory and old-set fixation are derived from the original
hull and its actual enumeration, not imposed as model properties. -/
theorem fixedLogicalGroundProperties_of_hull
    (f : ℕ → ZFSet → ZFSet → ZFSet)
    (hfPair : ∀ a b, f 0 a b = ZFSet.pair a b) :
    letI := membershipExpansionStructure (logicalClausePredicates (P := P)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T)
      (A : ZFSet) (_hAt : A.IsTransitive)
      (_hS : ∀ x ∈ A, SetUniverse.mk x ∈ expandedMembershipReduct T)
      (_hAS : SetUniverse.mk A ∈ expandedMembershipReduct T)
      (_hn : ∀ n, finiteOrdinal n ∈ expandedMembershipReduct T)
      (_hw : omega ∈ expandedMembershipReduct T)
      (_hPA : P ∈ A) (_hOA : forcingOrderTable (P := P) ∈ A)
      (_hBase : ∀ k (a b : expandedMembershipReduct T),
        SetUniverse.mk (logicalHullFunctions (P := P) k a.val.value b.val.value) ∈
          expandedMembershipReduct T),
      FixedLogicalGroundProperties (P := P) (transitiveModelSet e) A := by
  classical
  let := membershipExpansionStructure (logicalClausePredicates (P := P)) f
  intro T e A hAt hS hAS hn hw hPA hOA hf
  let S := expandedMembershipReduct T
  let M := transitiveModelSet e
  have hc := transitiveModelSet_countable e
  have ht := transitiveModelSet_transitive e
  have hTheory := transitiveModelStructure_model e
  have hP : SetUniverse.mk P ∈ S := hS P hPA
  have hO : SetUniverse.mk (forcingOrderTable (P := P)) ∈ S := hS _ hOA
  have hfixA := collapseElement_fixed_transitiveSet e hAt hS hAS
  have hAM : A ∈ M := mem_transitiveModelSet_of_fixed e ⟨⟨A⟩,hAS⟩ hfixA
  have hASubset : A ⊆ M := by
    intro x hx
    exact mem_transitiveModelSet_of_fixed e ⟨⟨x⟩,hS x hx⟩
      (collapseElement_fixed_of_transitive e hAt hS _ hx)
  have himage (x : S) : collapseElement e x ∈ M :=
    (mem_collapseRange _ _).mpr ⟨e.symm x,rfl⟩
  have hlift (x : ZFSet) (hx : x ∈ M) : ∃ X : S, collapseElement e X = x := by
    obtain ⟨i,hi⟩ := (mem_collapseRange _ _).mp hx
    exact ⟨e i,by simpa only [collapseElement,e.symm_apply_apply,modelCollapse] using hi⟩
  have hprops : FixedLogicalGroundProperties (P := P) M A := by
    refine ⟨hc,ht,hTheory,hAM,hASubset,?_,?_,hASubset hPA,hASubset hOA,?_,?_,?_,?_,?_⟩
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
      rw [← hX,← hY,← expansion_EqDecision_expandedHull_eq
        (logicalClausePredicates (P := P)) f logicalClausePredicates_zero logicalClausePredicates_one
        T e A hAt hS hPA hO X Y]
      let D : S := ⟨⟨EqDecision (P := P) X.val.value Y.val.value⟩,hf 4 X Y⟩
      have hi := himage D
      rw [collapseElement_fixed_subset e hAt hS hPA D (EqDecision_subset _ _)] at hi
      exact hi
    · intro σ hσ τ hτ p
      obtain ⟨X,hX⟩ := hlift σ hσ
      obtain ⟨Y,hY⟩ := hlift τ hτ
      rw [← hX,← hY,← expansion_memWitnessDense_expandedHull_eq
        (logicalClausePredicates (P := P)) f logicalClausePredicates_zero logicalClausePredicates_one
        T e A hAt hS hPA hO X Y p]
      let pt := fixedConditionHull hAt hS hPA p
      let t : S := ⟨⟨ZFSet.pair X.val.value Y.val.value⟩,elementary_pair_mem S X Y⟩
      have hD : SetUniverse.mk (memWitnessDense p X.val.value Y.val.value) ∈ S := by
        simpa only [pt,t,fixedConditionHull_value,logicalHullFunctions_witness] using hf 5 pt t
      let D : S := ⟨⟨memWitnessDense p X.val.value Y.val.value⟩,hD⟩
      have hi := himage D
      rw [collapseElement_fixed_subset e hAt hS hPA D (memWitnessDense_subset p _ _)] at hi
      exact hi
    · intro n φ v hv
      let V : Fin n → S := fun i => (hlift (v i) (hv i)).choose
      have hV : (fun i => collapseElement e (V i)) = v := funext fun i => (hlift _ (hv i)).choose_spec
      rw [← hV,← logicalDecision_expandedHull_eq f hfPair
        T e hn A hAt hS hPA hO φ V]
      let c := CodedCohen.valuationCodeHull S hn V
      let d : S := ⟨finiteOrdinal 0,hn 0⟩
      have hD : SetUniverse.mk (logicalDecision (P := P) Set.univ φ
          (fun i => (V i).val.value)) ∈ S := by
        simpa only [c,CodedCohen.valuationCodeHull_value,d,logicalHullFunctions_decision] using
          hf (Encodable.encode (false,(⟨n,φ⟩ : Σ n, CodedCohen.Formula n)) + 6) c d
      let D : S := ⟨⟨logicalDecision (P := P) Set.univ φ (fun i => (V i).val.value)⟩,hD⟩
      have hi := himage D
      rw [collapseElement_fixed_subset e hAt hS hPA D (logicalDecision_subset _ _ _)] at hi
      exact hi
    · intro n φ v hv p
      let V : Fin n → S := fun i => (hlift (v i) (hv i)).choose
      have hV : (fun i => collapseElement e (V i)) = v := funext fun i => (hlift _ (hv i)).choose_spec
      rw [← hV,← allCounterexampleDense_expandedHull_eq f hfPair
        T e hn A hAt hS hPA hO φ V p]
      let c := CodedCohen.valuationCodeHull S hn V
      let pt := fixedConditionHull hAt hS hPA p
      have hD : SetUniverse.mk (allCounterexampleDense Set.univ φ
          (fun i => (V i).val.value) p) ∈ S := by
        simpa only [c,CodedCohen.valuationCodeHull_value,pt,fixedConditionHull_value,
          logicalHullFunctions_counterexample] using
          hf (Encodable.encode (true,(⟨n+1,φ⟩ : Σ n, CodedCohen.Formula n)) + 6) c pt
      let D : S := ⟨⟨allCounterexampleDense Set.univ φ (fun i => (V i).val.value) p⟩,hD⟩
      have hi := himage D
      rw [collapseElement_fixed_subset e hAt hS hPA D (allCounterexampleDense_subset _ _ _ _)] at hi
      exact hi
  exact hprops

theorem exists_fixed_operator_logical_ground
    (extra : ℕ → ZFSet → ZFSet → ZFSet)
    (A : ZFSet) (hAc : {x : ZFSet | x ∈ A}.Countable) (hAt : A.IsTransitive)
    (hPA : P ∈ A) (hOA : forcingOrderTable (P := P) ∈ A) :
    letI := membershipExpansionStructure (logicalClausePredicates (P := P))
      (operatorHullFunctions (P := P) extra)
    ∃ T : expandedMembershipLanguage.ElementarySubstructure SetUniverse,
    ∃ e : ℕ ≃ expandedMembershipReduct T,
      (∀ x ∈ A, SetUniverse.mk x ∈ expandedMembershipReduct T) ∧
      (∀ n, finiteOrdinal n ∈ expandedMembershipReduct T) ∧
      (∀ k (a b : expandedMembershipReduct T),
        SetUniverse.mk (logicalHullFunctions (P := P) k a.val.value b.val.value) ∈ expandedMembershipReduct T) ∧
      (∀ k (a b : expandedMembershipReduct T),
        SetUniverse.mk (extra k a.val.value b.val.value) ∈ expandedMembershipReduct T) ∧
      FixedLogicalGroundProperties (P := P) (transitiveModelSet e) A ∧
      ∀ F : Order.PFilter (CodedCondition P),
        (∀ D ∈ transitiveModelSet e, CodedDense P D → ∃ q ∈ F, q.val ∈ D) →
          AtomicTruth (transitiveModelSet e) F ∧ LogicalTruth (transitiveModelSet e) F := by
  classical
  let f := operatorHullFunctions (P := P) extra
  let := membershipExpansionStructure (logicalClausePredicates (P := P)) f
  obtain ⟨T,e,hs,_,_,_,_,hS,hASpec,_,_,_,hAll⟩ :=
    exists_countable_fixed_expandedMembershipHull (logicalClausePredicates (P := P)) f
      A hAc hAt ∅ Set.countable_empty
  let S := expandedMembershipReduct T
  let M := transitiveModelSet e
  have hn : ∀ n, finiteOrdinal n ∈ S := fun n => hs (finiteOrdinal_mem_seed _ n)
  have hf (k) (a b : S) :
      SetUniverse.mk (logicalHullFunctions (P := P) k a.val.value b.val.value) ∈ S := by
    simpa only [f,operatorHullFunctions_even] using hAll (2*k) a b
  have hExtra (k) (a b : S) : SetUniverse.mk (extra k a.val.value b.val.value) ∈ S := by
    simpa only [f,operatorHullFunctions_odd] using hAll (2*k+1) a b
  have hAS : SetUniverse.mk A ∈ S := hASpec.choose
  have hw : omega ∈ S := hs (omega_mem_seed _)
  have hprops := fixedLogicalGroundProperties_of_hull f (operatorHullFunctions_pair extra)
    T e A hAt hS hAS hn hw hPA hOA hf
  refine ⟨T,e,hS,hn,hf,hExtra,hprops,?_⟩
  obtain ⟨_,ht,_,_,_,_,_,_,_,_,hD,hW,hLD,hLW⟩ := hprops
  exact fun F hg => logical_truth_of_model_generic M ht hD hW hLD hLW F hg


end TuringJump.Models.SetForcing
