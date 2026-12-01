module

import TuringJump.Models.Collapse.Ordinal

public import TuringJump.Models.Canonical.HierarchyName
public import TuringJump.Models.Definability.EquivariantCollapse
public import TuringJump.Models.Ordinals.CollapseSegments
public import TuringJump.Models.Moving.UnionNameCollapse

/-! Actual moving ordinal-stage transport for the active-child hierarchy.
The original ordinal moves to its collapsed rank; no original predecessor
coverage or native stage-membership property is assumed. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.DefinabilityName.CanonicalCollapse
open FirstOrder FirstOrder.Language Order
open CodedCohen (decodeNamePair decodeNamePair_pair)
variable {P : ZFSet} [Preorder (CodedCondition P)]

/-- Actual original hierarchy evaluation on a set-coded ordinal argument.
All set codes have a rank, so the function is total on malformed arguments. -/
noncomputable def stageNameFunction (a ocode : ZFSet) : ZFSet :=
  canonicalHierarchyName (P := P) Set.univ (decodeNamePair a).1 (decodeNamePair a).2 ocode.rank

/-- The actual family name used at an original ordinal limit. -/
noncomputable def stageFamilyFunction (a ocode : ZFSet) : ZFSet :=
  codedFamilyName (decodeNamePair a).1 (fun b : Set.Iio ocode.rank =>
    canonicalHierarchyName (P := P) Set.univ (decodeNamePair a).1 (decodeNamePair a).2 b.val)

/-- Pick an actual original predecessor ordinal witnessing a retained family
entry. This is a countable operator, with no uniform satisfaction hypothesis. -/
noncomputable def stageFamilyWitness (a oz : ZFSet) : ZFSet := by
  classical
  let o := (decodeNamePair oz).1.rank
  let z := (decodeNamePair oz).2
  exact if h : ∃ b : Set.Iio o,
      ZFSet.pair (canonicalHierarchyName (P := P) Set.univ (decodeNamePair a).1
        (decodeNamePair a).2 b.val) (decodeNamePair a).1 = z then
    h.choose.val.toZFSet else ∅


@[simp] theorem stageFamilyFunction_code (top seed : ZFSet) (o : Ordinal) :
    stageFamilyFunction (P := P) (ZFSet.pair top seed) o.toZFSet =
      codedFamilyName top (fun b : Set.Iio o => canonicalHierarchyName (P := P) Set.univ top seed b.val) := by
  apply ZFSet.ext
  intro z
  simp only [stageFamilyFunction,mem_codedFamilyName,decodeNamePair_pair]
  rw [Ordinal.rank_toZFSet]

theorem stageFamilyWitness_spec (top seed : ZFSet) (o : Ordinal) (z : ZFSet)
    (hz : z ∈ stageFamilyFunction (P := P) (ZFSet.pair top seed) o.toZFSet) :
    ∃ b < o,
      stageFamilyWitness (P := P) (ZFSet.pair top seed) (ZFSet.pair o.toZFSet z) = b.toZFSet ∧
      ZFSet.pair (canonicalHierarchyName (P := P) Set.univ top seed b) top = z := by
  classical
  have hz' : ∃ b : Set.Iio (decodeNamePair (ZFSet.pair o.toZFSet z)).1.rank,
      ZFSet.pair (canonicalHierarchyName (P := P) Set.univ
        (decodeNamePair (ZFSet.pair top seed)).1
        (decodeNamePair (ZFSet.pair top seed)).2 b.val)
        (decodeNamePair (ZFSet.pair top seed)).1 =
          (decodeNamePair (ZFSet.pair o.toZFSet z)).2 := by
    rw [decodeNamePair_pair]
    simpa only [stageFamilyFunction,mem_codedFamilyName,decodeNamePair_pair] using hz
  refine ⟨hz'.choose.val,?_,?_,?_⟩
  · have hb := hz'.choose.property
    change hz'.choose.val < (decodeNamePair (ZFSet.pair o.toZFSet z)).1.rank at hb
    have he : (decodeNamePair (ZFSet.pair o.toZFSet z)).1.rank = o := by
      rw [decodeNamePair_pair,Ordinal.rank_toZFSet]
    exact hb.trans_eq he
  · exact dite_eq_left hz'
  · simpa only [decodeNamePair_pair] using hz'.choose_spec

/-- The actual countable functions required for original hierarchy retention.
The previous Def-name operators are included literally at indices k+4. -/
noncomputable def hierarchyFunctions : ℕ → ZFSet → ZFSet → ZFSet
  | 0 => ZFSet.pair
  | 1 => stageNameFunction (P := P)
  | 2 => stageFamilyFunction (P := P)
  | 3 => stageFamilyWitness (P := P)
  | k+4 => EquivariantCollapse.collapseFunctions (P := P) k


@[simp] theorem hierarchyFunctions_family (a b : ZFSet) :
    hierarchyFunctions (P := P) 2 a b = stageFamilyFunction (P := P) a b := rfl

@[simp] theorem hierarchyFunctions_witness (a b : ZFSet) :
    hierarchyFunctions (P := P) 3 a b = stageFamilyWitness (P := P) a b := rfl

@[simp] theorem hierarchyFunctions_defOperators (k : ℕ) (a b : ZFSet) :
    hierarchyFunctions (P := P) (k+4) a b = EquivariantCollapse.collapseFunctions (P := P) k a b := rfl


private theorem hierarchy_function_mem_hull
    (f : ℕ → ZFSet → ZFSet → ZFSet)
    (hf : ∀ k, ∃ j, ∀ a b, f j a b = hierarchyFunctions (P := P) k a b) :
    letI := membershipExpansionStructure (SetForcing.logicalClausePredicates (P := P)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (k : ℕ) (x y : expandedMembershipReduct T),
      SetUniverse.mk (hierarchyFunctions (P := P) k x.val.value y.val.value) ∈
        expandedMembershipReduct T := by
  let := membershipExpansionStructure (SetForcing.logicalClausePredicates (P := P)) f
  intro T k x y
  obtain ⟨j,hj⟩ := hf k
  rw [← hj]
  exact T.toSubstructure.fun_mem
    (Sum.inr (⟨j,rfl⟩ : membershipExpansionLanguage.Functions 2))
    ![x.val,y.val] (by intro i; exact Fin.cases x.property (fun j => Fin.cases y.property (fun k => Fin.elim0 k) j) i)


/-- Actual retention of the whole original family name at a retained ordinal. -/
theorem hierarchyFamily_mem_hull
    (f : ℕ → ZFSet → ZFSet → ZFSet)
    (hf : ∀ k, ∃ j, ∀ a b, f j a b = hierarchyFunctions (P := P) k a b) :
    letI := membershipExpansionStructure (SetForcing.logicalClausePredicates (P := P)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (top seed O : expandedMembershipReduct T) (o : Ordinal)
      (_hO : O.val.value = o.toZFSet),
      SetUniverse.mk (codedFamilyName top.val.value
        (fun b : Set.Iio o => canonicalHierarchyName (P := P) Set.univ top.val.value seed.val.value b.val)) ∈
        expandedMembershipReduct T := by
  let := membershipExpansionStructure (SetForcing.logicalClausePredicates (P := P)) f
  intro T top seed O o hO
  let S := expandedMembershipReduct T
  let A : S := ⟨⟨ZFSet.pair top.val.value seed.val.value⟩,elementary_pair_mem S top seed⟩
  have hh := hierarchy_function_mem_hull f hf T 2 A O
  simpa only [hierarchyFunctions_family,A,hO,stageFamilyFunction_code] using hh

/-- Every retained entry of the whole original stage family has an actual
retained original ordinal witness. No name or ordinal coverage is assumed. -/
theorem exists_retained_family_predecessor
    (f : ℕ → ZFSet → ZFSet → ZFSet)
    (hf : ∀ k, ∃ j, ∀ a b, f j a b = hierarchyFunctions (P := P) k a b) :
    letI := membershipExpansionStructure (SetForcing.logicalClausePredicates (P := P)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (top seed O Z : expandedMembershipReduct T) (o : Ordinal)
      (_hO : O.val.value = o.toZFSet)
      (_hZ : Z.val.value ∈ codedFamilyName top.val.value
        (fun b : Set.Iio o => canonicalHierarchyName (P := P) Set.univ top.val.value seed.val.value b.val)),
      ∃ b < o, SetUniverse.mk b.toZFSet ∈ expandedMembershipReduct T ∧
        ZFSet.pair (canonicalHierarchyName (P := P) Set.univ top.val.value seed.val.value b)
          top.val.value = Z.val.value := by
  let := membershipExpansionStructure (SetForcing.logicalClausePredicates (P := P)) f
  intro T top seed O Z o hO hZ
  let S := expandedMembershipReduct T
  let A : S := ⟨⟨ZFSet.pair top.val.value seed.val.value⟩,elementary_pair_mem S top seed⟩
  let OZ : S := ⟨⟨ZFSet.pair O.val.value Z.val.value⟩,elementary_pair_mem S O Z⟩
  have hh := hierarchy_function_mem_hull f hf T 3 A OZ
  rw [hierarchyFunctions_witness] at hh
  obtain ⟨b,hb,he,hpair⟩ := stageFamilyWitness_spec (P := P)
    top.val.value seed.val.value o Z.val.value (by rw [stageFamilyFunction_code]; exact hZ)
  refine ⟨b,hb,?_,hpair⟩
  simpa only [A,OZ,hO,he] using hh

private theorem collapse_family_of_stages
    (f : ℕ → ZFSet → ZFSet → ZFSet)
    (hf : ∀ k, ∃ j, ∀ a b, f j a b = hierarchyFunctions (P := P) k a b) :
    letI := membershipExpansionStructure (SetForcing.logicalClausePredicates (P := P)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T)
      (hPS : SetUniverse.mk P ∈ expandedMembershipReduct T)
      (top seed O Family : expandedMembershipReduct T) (o : Ordinal)
      (hO : O.val.value = o.toZFSet)
      (_hFamily : Family.val.value = codedFamilyName top.val.value
        (fun a : Set.Iio o => canonicalHierarchyName (P := P) Set.univ top.val.value seed.val.value a.val)),
      let Pcode : expandedMembershipReduct T := ⟨⟨P⟩,hPS⟩
      letI := movingConditionPreorder e Pcode
      let E := retainedOrdinalSegmentOrderIso e O hO
      (∀ a : retainedOrdinalSegment (expandedMembershipReduct T) o,
        ∃ W : expandedMembershipReduct T,
          W.val.value = canonicalHierarchyName (P := P) Set.univ top.val.value seed.val.value a.val ∧
          collapseElement e W = canonicalHierarchyName (P := collapseElement e Pcode)
            {x | x ∈ transitiveModelSet e} (collapseElement e top) (collapseElement e seed) (E a).val) →
      collapseElement e Family = codedFamilyName (collapseElement e top)
        (fun b : Set.Iio (collapseElement e O).rank =>
          canonicalHierarchyName (P := collapseElement e Pcode) {x | x ∈ transitiveModelSet e}
            (collapseElement e top) (collapseElement e seed) b.val) := by
  let := membershipExpansionStructure (SetForcing.logicalClausePredicates (P := P)) f
  intro T e hPS top seed O Family o hO hFamily
  let S := expandedMembershipReduct T
  let Pcode : S := ⟨⟨P⟩,hPS⟩
  let := movingConditionPreorder e Pcode
  let E := retainedOrdinalSegmentOrderIso e O hO
  dsimp only
  intro hstage
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨Z,hZ,hcollapse⟩ := (mem_collapseElement e Family z).mp hz
    obtain ⟨a,ha,haS,hpair⟩ := exists_retained_family_predecessor f hf T top seed O Z o hO
      (by rw [← hFamily]; exact hZ)
    let a' : retainedOrdinalSegment S o := ⟨a,ha,haS⟩
    obtain ⟨W,hW,hWcollapse⟩ := hstage a'
    have hZ : Z.val.value = ZFSet.pair W.val.value top.val.value :=
      hpair.symm.trans (congrArg (fun x => ZFSet.pair x top.val.value) hW.symm)
    have hzpair := collapseElement_pair e W top Z hZ
    apply (mem_codedFamilyName _ _ z).mpr
    refine ⟨E a',?_⟩
    rw [← hWcollapse,← hzpair]
    exact hcollapse
  · intro hz
    obtain ⟨b,hb⟩ := (mem_codedFamilyName _ _ z).mp hz
    let a := E.symm b
    obtain ⟨W,hW,hWcollapse⟩ := hstage a
    have hEa : E a = b := E.apply_symm_apply b
    have hm : ZFSet.pair W.val.value top.val.value ∈ Family.val.value := by
      rw [hFamily]
      apply (mem_codedFamilyName _ _ _).mpr
      exact ⟨⟨a.val,a.property.1⟩,congrArg (fun x => ZFSet.pair x top.val.value) hW.symm⟩
    have hh := (pair_mem_collapseElement_iff e W top Family).mpr hm
    rw [hWcollapse,hEa,hb] at hh
    exact hh

/-- The original ordinal-indexed hierarchy name is retained and collapses to
exactly the native hierarchy at the moved ordinal. The full retained ordinal
segment, every successor and every limit family are constructed below. -/
theorem exists_hull_canonicalHierarchyName_moving
    (f : ℕ → ZFSet → ZFSet → ZFSet)
    (hfPair : ∀ a b, f 0 a b = ZFSet.pair a b)
    (hfH : ∀ k, ∃ j, ∀ a b, f j a b = hierarchyFunctions (P := P) k a b)
    (hfU : ∀ k, ∃ j, ∀ a b, f j a b = MovingUnionNameCollapse.collapseFunctions (P := P) k a b) :
    letI := membershipExpansionStructure (SetForcing.logicalClausePredicates (P := P)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T)
      (_hn : ∀ k, finiteOrdinal k ∈ expandedMembershipReduct T)
      (hPS : SetUniverse.mk P ∈ expandedMembershipReduct T)
      (_hOS : SetUniverse.mk (SetForcing.forcingOrderTable (P := P)) ∈ expandedMembershipReduct T)
      (top seed : expandedMembershipReduct T) (o : Ordinal)
      (O : expandedMembershipReduct T) (_hO : O.val.value = o.toZFSet),
      let Pcode : expandedMembershipReduct T := ⟨⟨P⟩,hPS⟩
      letI := movingConditionPreorder e Pcode
      ∃ W : expandedMembershipReduct T,
        W.val.value = canonicalHierarchyName (P := P) Set.univ top.val.value seed.val.value o ∧
        collapseElement e W = canonicalHierarchyName (P := collapseElement e Pcode)
          {x | x ∈ transitiveModelSet e} (collapseElement e top) (collapseElement e seed)
            (collapseElement e O).rank := by
  let := membershipExpansionStructure (SetForcing.logicalClausePredicates (P := P)) f
  intro T e hn hPS hOS top seed o
  let S := expandedMembershipReduct T
  let Pcode : S := ⟨⟨P⟩,hPS⟩
  let := movingConditionPreorder e Pcode
  have hfD : ∀ k, ∃ j, ∀ a b, f j a b = EquivariantCollapse.collapseFunctions (P := P) k a b := by
    intro k
    obtain ⟨j,hj⟩ := hfH (k+4)
    exact ⟨j,fun a b => (hj a b).trans (hierarchyFunctions_defOperators k a b)⟩
  induction o using Ordinal.limitRecOn with
  | zero =>
    intro O hO
    have hRank : (collapseElement e O).rank = 0 := by
      rw [collapseElement_ordinal_zero e O hO,Ordinal.rank_toZFSet]
    exact ⟨seed,by simp,by simp only [hRank,canonicalHierarchyName_zero]⟩
  | add_one o ih =>
    intro O hO
    let A : S := ⟨⟨o.toZFSet⟩,elementary_ordinal_predecessor_mem S O hO⟩
    obtain ⟨V,hV,hVcollapse⟩ := ih A rfl
    obtain ⟨W,hW,hWcollapse⟩ := EquivariantCollapse.exists_hull_equivariantDefName_moving f hfPair hfD T e hn hPS hOS V
    have hRank : (collapseElement e O).rank = (collapseElement e A).rank + 1 :=
      collapseElement_ordinal_successor_rank e O hO
    refine ⟨W,?_,?_⟩
    · rw [canonicalHierarchyName_add_one,← hV]
      exact hW
    · rw [hRank,canonicalHierarchyName_add_one,← hVcollapse]
      exact hWcollapse
  | limit o ho ih =>
    intro O hO
    let Family : S := ⟨⟨codedFamilyName top.val.value
      (fun a : Set.Iio o => canonicalHierarchyName (P := P) Set.univ top.val.value seed.val.value a.val)⟩,
        hierarchyFamily_mem_hull f hfH T top seed O o hO⟩
    obtain ⟨W,hW,hWcollapse⟩ := MovingUnionNameCollapse.exists_hull_unionName_moving
      f hfPair hfU T e hPS hOS Family
    have hFamily := collapse_family_of_stages f hfH T e hPS top seed O Family o hO rfl
      (by
        intro a
        simpa only [retainedOrdinalSegmentOrderIso_apply] using
          ih a.val a.property.1 (retainedOrdinalHull a) rfl)
    have ho' := collapseElement_ordinal_limit e O hO ho
    refine ⟨W,?_,?_⟩
    · simpa only [canonicalHierarchyName_limit _ _ _ ho,SetForcing.codedIndexedUnionName,Family] using hW
    · rw [canonicalHierarchyName_limit _ _ _ ho',SetForcing.codedIndexedUnionName]
      rw [hWcollapse,hFamily]


/-- All native ordinal stages are actual names in the same ground. This
quantifies only ordinals whose set codes belong to that ground, and realizes
the stage-membership premise of the external valuation theorem. -/
theorem canonicalHierarchyName_native_mem
    (f : ℕ → ZFSet → ZFSet → ZFSet)
    (hfPair : ∀ a b, f 0 a b = ZFSet.pair a b)
    (hfH : ∀ k, ∃ j, ∀ a b, f j a b = hierarchyFunctions (P := P) k a b)
    (hfU : ∀ k, ∃ j, ∀ a b, f j a b = MovingUnionNameCollapse.collapseFunctions (P := P) k a b) :
    letI := membershipExpansionStructure (SetForcing.logicalClausePredicates (P := P)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T)
      (_hn : ∀ k, finiteOrdinal k ∈ expandedMembershipReduct T)
      (hPS : SetUniverse.mk P ∈ expandedMembershipReduct T)
      (_hOS : SetUniverse.mk (SetForcing.forcingOrderTable (P := P)) ∈ expandedMembershipReduct T),
      let Pcode : expandedMembershipReduct T := ⟨⟨P⟩,hPS⟩
      letI := movingConditionPreorder e Pcode
      ∀ top ∈ transitiveModelSet e, ∀ seed ∈ transitiveModelSet e,
      ∀ o : Ordinal, o.toZFSet ∈ transitiveModelSet e →
        canonicalHierarchyName (P := collapseElement e Pcode) {x | x ∈ transitiveModelSet e}
          top seed o ∈ transitiveModelSet e := by
  let := membershipExpansionStructure (SetForcing.logicalClausePredicates (P := P)) f
  intro T e hn hPS hOS
  let S := expandedMembershipReduct T
  let Pcode : S := ⟨⟨P⟩,hPS⟩
  let := movingConditionPreorder e Pcode
  dsimp only
  intro top htop seed hseed o ho
  have hlift (x : ZFSet) (hx : x ∈ transitiveModelSet e) : ∃ X : S, collapseElement e X = x := by
    obtain ⟨i,hi⟩ := (mem_collapseRange _ _).mp hx
    exact ⟨e i,by simpa only [collapseElement,modelCollapse,e.symm_apply_apply] using hi⟩
  obtain ⟨Top,hTop⟩ := hlift top htop
  obtain ⟨Seed,hSeed⟩ := hlift seed hseed
  obtain ⟨O,hO⟩ := hlift o.toZFSet ho
  have hOrdinal := ordinal_of_collapseElement_ordinal e O (hO.symm ▸ ZFSet.isOrdinal_toZFSet o)
  obtain ⟨W,_,hW⟩ := exists_hull_canonicalHierarchyName_moving f hfPair hfH hfU T e hn hPS hOS
    Top Seed O.val.value.rank O hOrdinal.toZFSet_rank_eq.symm
  have hm : collapseElement e W ∈ transitiveModelSet e :=
    (mem_collapseRange _ _).mpr ⟨e.symm W,by simp only [collapseElement,modelCollapse]⟩
  simpa only [hW,hTop,hSeed,hO,Ordinal.rank_toZFSet] using hm


/-- One actual countable family containing both the hierarchy and union-name
constructors and witnesses. -/
noncomputable def hierarchyCollapseFunctions (k : ℕ) (a b : ZFSet) : ZFSet :=
  if k % 2 = 0 then hierarchyFunctions (P := P) (k/2) a b
  else MovingUnionNameCollapse.collapseFunctions (P := P) (k/2) a b

@[simp] theorem hierarchyCollapseFunctions_even (k : ℕ) (a b : ZFSet) :
    hierarchyCollapseFunctions (P := P) (2*k) a b = hierarchyFunctions (P := P) k a b := by
  have hm : 2*k % 2 = 0 := by omega
  have hd : 2*k / 2 = k := by omega
  simp only [hierarchyCollapseFunctions,hm,ite_eq_left,hd]

@[simp] theorem hierarchyCollapseFunctions_odd (k : ℕ) (a b : ZFSet) :
    hierarchyCollapseFunctions (P := P) (2*k+1) a b =
      MovingUnionNameCollapse.collapseFunctions (P := P) k a b := by
  have hm : (2*k+1) % 2 ≠ 0 := by omega
  have hd : (2*k+1) / 2 = k := by omega
  simp only [hierarchyCollapseFunctions,ite_eq_right hm,hd]


end TuringJump.Models.DefinabilityName.CanonicalCollapse
