module

public import TuringJump.Models.SetForcing.PositiveRealNames
public import TuringJump.Models.MovingForcing.ZFCExtension

/-! The all-positive normalization constructor commutes with an actual moving
poset collapse. Its original hull closure is supplied by a concrete operator
family; no off-hull conditions or ambient powersets are silently retained. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.SetForcing
open FirstOrder

variable {P : ZFSet} [Preorder (CodedCondition P)]

/-- Concrete binary operators retaining checking, unchecking, and positive-bit
normalization for every first argument which is an original condition. -/
noncomputable def positiveRealNameHullFunctions (k : ℕ) (a b : ZFSet) : ZFSet := by
  classical
  exact match k with
  | 0 => codedCheck a b
  | 1 => codedUncheck a b
  | _ => if ha : a ∈ P then positiveRealName (⟨a,ha⟩ : CodedCondition P) b else ∅

/-- Actual ambient atomic forcing and actual checked-name transport identify
every original positive entry with its native counterpart. The original poset
and its condition set move; closure of native normalization is a conclusion. -/
theorem collapseElement_positiveRealName_moving
    (f : ℕ → ZFSet → ZFSet → ZFSet) :
    letI := membershipExpansionStructure (logicalClausePredicates (P := P)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T)
      (_hn : ∀ n, finiteOrdinal n ∈ expandedMembershipReduct T)
      (hPS : SetUniverse.mk P ∈ expandedMembershipReduct T)
      (_hOS : SetUniverse.mk (forcingOrderTable (P := P)) ∈ expandedMembershipReduct T)
      (_hcheck : ∀ top x : expandedMembershipReduct T,
        SetUniverse.mk (codedCheck top.val.value x.val.value) ∈ expandedMembershipReduct T)
      (_huncheck : ∀ top x : expandedMembershipReduct T,
        SetUniverse.mk (codedUncheck top.val.value x.val.value) ∈ expandedMembershipReduct T)
      (hpos : ∀ top : HullCondition (expandedMembershipReduct T) P,
        ∀ tau : expandedMembershipReduct T,
        SetUniverse.mk (positiveRealName top.val tau.val.value) ∈ expandedMembershipReduct T)
      (top : HullCondition (expandedMembershipReduct T) P)
      (tau : expandedMembershipReduct T),
      let Pcode : expandedMembershipReduct T := ⟨⟨P⟩,hPS⟩
      letI := movingConditionPreorder e Pcode
      collapseElement e ⟨⟨positiveRealName top.val tau.val.value⟩,hpos top tau⟩ =
        positiveRealName (movingConditionEquiv e Pcode top) (collapseElement e tau) := by
  let := membershipExpansionStructure (logicalClausePredicates (P := P)) f
  intro T e hn hPS hOS hcheck huncheck hpos top tau
  let S := expandedMembershipReduct T
  let Pcode : S := ⟨⟨P⟩,hPS⟩
  let Ocode : S := ⟨⟨forcingOrderTable (P := P)⟩,hOS⟩
  let := movingConditionPreorder e Pcode
  let topS := hullConditionElement top
  let checkS (n : ℕ) : S :=
    ⟨⟨codedCheck top.val.val (finiteOrdinal n).value⟩,hcheck topS ⟨finiteOrdinal n,hn n⟩⟩
  have hcheckEq (n : ℕ) : collapseElement e (checkS n) =
      codedCheck (movingConditionEquiv e Pcode top).val (finiteOrdinal n).value := by
    have h := collapseElement_check e hcheck huncheck topS ⟨finiteOrdinal n,hn n⟩
    rw [collapseElement_numeral e hn n] at h
    exact h
  have hbit (n : ℕ) (q : HullCondition S P) :
      ForcesMem q.val (codedCheck top.val.val (finiteOrdinal n).value) tau.val.value ↔
      ForcesMem (movingConditionEquiv e Pcode q)
        (codedCheck (movingConditionEquiv e Pcode top).val (finiteOrdinal n).value)
        (collapseElement e tau) := by
    have h := (expansion_atomicForcing_moving_collapse
      (logicalClausePredicates (P := P)) f T e Pcode Ocode rfl
      logicalClausePredicates_zero logicalClausePredicates_one (checkS n) tau q).1
    simpa only [hcheckEq n] using h
  let N : S := ⟨⟨positiveRealName top.val tau.val.value⟩,hpos top tau⟩
  apply ZFSet.ext
  intro z
  rw [mem_collapseElement,mem_positiveRealName]
  constructor
  · rintro ⟨Y,hY,hz⟩
    obtain ⟨n,q,hpair,hforce⟩ := (mem_positiveRealName top.val tau.val.value Y.val.value).mp hY
    have hpS : SetUniverse.mk (ZFSet.pair (codedCheck top.val.val (finiteOrdinal n).value) q.val) ∈ S :=
      (SetUniverse.ext hpair) ▸ Y.property
    have hqS : SetUniverse.mk q.val ∈ S := (elementary_pair_components_mem S _ _ hpS).2
    let qh : HullCondition S P := ⟨q,hqS⟩
    refine ⟨n,movingConditionEquiv e Pcode qh,?_,(hbit n qh).mp hforce⟩
    have hc := collapseElement_pair e (checkS n) (hullConditionElement qh) Y hpair
    rw [hcheckEq n] at hc
    exact hz.symm.trans hc
  · rintro ⟨n,q,hz,hforce⟩
    let qh := (movingConditionEquiv e Pcode).symm q
    let Y : S := ⟨⟨ZFSet.pair (checkS n).val.value (hullConditionElement qh).val.value⟩,
      elementary_pair_mem S (checkS n) (hullConditionElement qh)⟩
    refine ⟨Y,?_,?_⟩
    · apply (mem_positiveRealName top.val tau.val.value Y.val.value).mpr
      refine ⟨n,qh.val,rfl,?_⟩
      apply (hbit n qh).mpr
      simpa only [qh,Equiv.apply_symm_apply] using hforce
    · rw [collapseElement_pair e (checkS n) (hullConditionElement qh) Y rfl,hcheckEq n]
      have hq := movingConditionEquiv_symm_val e Pcode q
      exact (congrArg (fun t => ZFSet.pair
        (codedCheck (movingConditionEquiv e Pcode top).val (finiteOrdinal n).value) t) hq).trans hz.symm

/-- Closure under the concrete original operators realizes native constructor
closure by the proved equality, rather than assuming it as a ground property. -/
theorem positiveRealName_native_closed_of_hull
    (f : ℕ → ZFSet → ZFSet → ZFSet) :
    letI := membershipExpansionStructure (logicalClausePredicates (P := P)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T)
      (_hn : ∀ n, finiteOrdinal n ∈ expandedMembershipReduct T)
      (hPS : SetUniverse.mk P ∈ expandedMembershipReduct T)
      (_hOS : SetUniverse.mk (forcingOrderTable (P := P)) ∈ expandedMembershipReduct T)
      (_hf : ∀ k (a b : expandedMembershipReduct T),
        SetUniverse.mk (positiveRealNameHullFunctions (P := P) k a.val.value b.val.value) ∈
          expandedMembershipReduct T),
      let Pcode : expandedMembershipReduct T := ⟨⟨P⟩,hPS⟩
      letI := movingConditionPreorder e Pcode
      ∀ (top : CodedCondition (collapseElement e Pcode)) (tau : ZFSet),
        tau ∈ transitiveModelSet e → positiveRealName top tau ∈ transitiveModelSet e := by
  let := membershipExpansionStructure (logicalClausePredicates (P := P)) f
  intro T e hn hPS hOS hf
  let S := expandedMembershipReduct T
  let Pcode : S := ⟨⟨P⟩,hPS⟩
  let := movingConditionPreorder e Pcode
  have hcheck (top x : S) : SetUniverse.mk (codedCheck top.val.value x.val.value) ∈ S := by
    simpa only [positiveRealNameHullFunctions] using hf 0 top x
  have huncheck (top x : S) : SetUniverse.mk (codedUncheck top.val.value x.val.value) ∈ S := by
    simpa only [positiveRealNameHullFunctions] using hf 1 top x
  have hpos (top : HullCondition S P) (tau : S) :
      SetUniverse.mk (positiveRealName top.val tau.val.value) ∈ S := by
    simpa only [positiveRealNameHullFunctions,hullConditionElement_value,
      dite_eq_left top.val.mem] using hf 2 (hullConditionElement top) tau
  change ∀ (top : CodedCondition (collapseElement e Pcode)) (tau : ZFSet),
    tau ∈ transitiveModelSet e → positiveRealName top tau ∈ transitiveModelSet e
  intro top tau htau
  let q := (movingConditionEquiv e Pcode).symm top
  obtain ⟨i,hi⟩ := (mem_collapseRange _ _).mp htau
  let sigma : S := e i
  have hsigma : collapseElement e sigma = tau := by
    convert hi using 1
    simp only [sigma,collapseElement,e.symm_apply_apply]
    rfl
  have hmem : collapseElement e ⟨⟨positiveRealName q.val sigma.val.value⟩,hpos q sigma⟩ ∈
      transitiveModelSet e := (mem_collapseRange _ _).mpr
        ⟨e.symm ⟨⟨positiveRealName q.val sigma.val.value⟩,hpos q sigma⟩,rfl⟩
  rw [collapseElement_positiveRealName_moving f T e hn hPS hOS hcheck huncheck hpos q sigma,
    hsigma] at hmem
  simpa only [q,Pcode,Equiv.apply_symm_apply] using hmem


end TuringJump.Models.SetForcing
