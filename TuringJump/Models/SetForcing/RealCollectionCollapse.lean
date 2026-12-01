module

public import TuringJump.Models.SetForcing.RealCollectionName
public import TuringJump.Models.SetForcing.PositiveRealNamesCollapse

/-! The whole-real collection constructor moves through an actual expanded
hull. A retained normalized entry does not retain its arbitrary original
preimage: that preimage is obtained by finite expanded elementarity. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.SetForcing
open FirstOrder FirstOrder.Language

variable {P : ZFSet} [Preorder (CodedCondition P)]

private def normalizationFiberClause (k : ℕ) :
    expandedMembershipLanguage.BoundedFormula Empty 3 :=
  (CodedCohen.clauseMem (3 : Fin 4) 1 ⊓
    (Term.func (Sum.inr (⟨k,rfl⟩ : membershipExpansionLanguage.Functions 2))
      ![Term.var (Sum.inr (0 : Fin 4)),Term.var (Sum.inr 3)]).bdEqual
      (Term.var (Sum.inr 2))).ex

private def normalizationFiberFormula (k : ℕ) : expandedMembershipLanguage.Formula (Fin 3) :=
  (normalizationFiberClause k).toFormula.relabel (Sum.elim Empty.elim id)

private theorem normalizationFiberFormula_realize {A : Type*}
    [expandedMembershipLanguage.Structure A] (k : ℕ) (v : Fin 3 → A) :
    (normalizationFiberFormula k).Realize v ↔
      (normalizationFiberClause k).Realize Empty.elim v := by
  simp only [normalizationFiberFormula,Formula.realize_relabel,BoundedFormula.realize_toFormula]
  have he : ((v ∘ Sum.elim Empty.elim id) ∘ Sum.inl) = (Empty.elim : Empty → A) :=
    funext fun i => Empty.elim i
  rw [he]
  rfl

private theorem normalizationFiber_ambient
    (f : ℕ → ZFSet → ZFSet → ZFSet) (k : ℕ) (v : Fin 3 → SetUniverse) :
    letI := membershipExpansionStructure (logicalClausePredicates (P := P)) f
    (normalizationFiberClause k).Realize Empty.elim v ↔
      ∃ nu : SetUniverse, nu.value ∈ (v 1).value ∧
        f k (v 0).value nu.value = (v 2).value := by
  let := membershipExpansionStructure (logicalClausePredicates (P := P)) f
  simp only [normalizationFiberClause,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    CodedCohen.clauseMem_realize,BoundedFormula.realize_bdEqual,Term.realize_func,Term.realize_var]
  change (∃ nu : SetUniverse, nu.value ∈ (v 1).value ∧
    (⟨f k (v 0).value nu.value⟩ : SetUniverse) = v 2) ↔ _
  simp only [SetUniverse.ext_iff]

private theorem normalizationFiber_hull
    (f : ℕ → ZFSet → ZFSet → ZFSet) (k : ℕ) :
    letI := membershipExpansionStructure (logicalClausePredicates (P := P)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (v : Fin 3 → expandedMembershipReduct T),
    letI := expandedMembershipReductStructure T
    (normalizationFiberClause k).Realize Empty.elim v ↔
      ∃ nu : expandedMembershipReduct T, nu.val.value ∈ (v 1).val.value ∧
        f k (v 0).val.value nu.val.value = (v 2).val.value := by
  let := membershipExpansionStructure (logicalClausePredicates (P := P)) f
  intro T v
  let := expandedMembershipReductStructure T
  simp only [normalizationFiberClause,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    CodedCohen.hull_clauseMem_realize,BoundedFormula.realize_bdEqual,Term.realize_func,Term.realize_var]
  constructor
  · rintro ⟨nu,hnu,he⟩
    exact ⟨nu,hnu,(expandedMembershipReduct_fun_value (logicalClausePredicates (P := P)) f T k
      (v 0) nu).symm.trans (congrArg (fun x => x.val.value) he)⟩
  · rintro ⟨nu,hnu,he⟩
    refine ⟨nu,hnu,?_⟩
    apply Subtype.ext
    apply SetUniverse.ext
    exact (expandedMembershipReduct_fun_value (logicalClausePredicates (P := P)) f T k
      (v 0) nu).trans he

/-- The actual operator symbol reflects a preimage while retaining its original
bounding set and normalized value. No preselected witness belongs-to-hull
hypothesis is used. -/
theorem normalizationFiber_retained
    (f : ℕ → ZFSet → ZFSet → ZFSet) (k : ℕ) :
    letI := membershipExpansionStructure (logicalClausePredicates (P := P)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (top K value : expandedMembershipReduct T),
      (∃ nu ∈ K.val.value, f k top.val.value nu = value.val.value) ↔
        ∃ nu : expandedMembershipReduct T, nu.val.value ∈ K.val.value ∧
          f k top.val.value nu.val.value = value.val.value := by
  let := membershipExpansionStructure (logicalClausePredicates (P := P)) f
  intro T top K value
  let := expandedMembershipReductStructure T
  have h := expandedMembershipReduct_map_formula T (normalizationFiberFormula k) ![top,K,value]
  dsimp only at h
  rw [normalizationFiberFormula_realize,normalizationFiberFormula_realize,
    normalizationFiber_ambient,normalizationFiber_hull] at h
  constructor
  · rintro ⟨nu,hnu,he⟩
    exact h.mp ⟨⟨nu⟩,hnu,he⟩
  · rintro ⟨nu,hnu,he⟩
    exact ⟨nu.val.value,hnu,he⟩

/-- The whole-real family name moves to the actual native constructor. A
retained family entry yields a retained candidate witness by expanded
function-symbol elementarity, not by assuming all old K-members retained. -/
theorem collapseElement_realCollectionName_moving
    (f : ℕ → ZFSet → ZFSet → ZFSet) (normalizationIndex : ℕ)
    (_hFnorm : ∀ (top : CodedCondition P) (tau : ZFSet),
      f normalizationIndex top.val tau = positiveRealName top tau) :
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
      (_hpos : ∀ top : HullCondition (expandedMembershipReduct T) P,
        ∀ tau : expandedMembershipReduct T,
        SetUniverse.mk (positiveRealName top.val tau.val.value) ∈ expandedMembershipReduct T)
      (hcollection : ∀ top : HullCondition (expandedMembershipReduct T) P,
        ∀ K : expandedMembershipReduct T,
        SetUniverse.mk (realCollectionName top.val K.val.value) ∈ expandedMembershipReduct T)
      (top : HullCondition (expandedMembershipReduct T) P)
      (K : expandedMembershipReduct T),
      let Pcode : expandedMembershipReduct T := ⟨⟨P⟩,hPS⟩
      letI := movingConditionPreorder e Pcode
      collapseElement e ⟨⟨realCollectionName top.val K.val.value⟩,hcollection top K⟩ =
        realCollectionName (movingConditionEquiv e Pcode top) (collapseElement e K) := by
  let := membershipExpansionStructure (logicalClausePredicates (P := P)) f
  intro T e hn hPS hOS hcheck huncheck hpos hcollection top K
  let S := expandedMembershipReduct T
  let Pcode : S := ⟨⟨P⟩,hPS⟩
  let := movingConditionPreorder e Pcode
  let topS := hullConditionElement top
  let W : S := ⟨⟨realCollectionName top.val K.val.value⟩,hcollection top K⟩
  have hNorm (nu : S) :=
    collapseElement_positiveRealName_moving f T e hn hPS hOS hcheck huncheck hpos top nu
  apply ZFSet.ext
  intro z
  rw [mem_collapseElement]
  change (∃ Y : S, Y.val.value ∈ realCollectionName top.val K.val.value ∧
    collapseElement e Y = z) ↔
    z ∈ codedFamilyName (movingConditionEquiv e Pcode top).val
      (fun nu : collapseElement e K =>
        positiveRealName (movingConditionEquiv e Pcode top) nu.val)
  rw [mem_codedFamilyName]
  constructor
  · rintro ⟨Y,hY,hz⟩
    obtain ⟨nu,hnu⟩ := (mem_codedFamilyName top.val.val
      (fun x : K.val.value => positiveRealName top.val x.val) Y.val.value).mp hY
    have hpS : SetUniverse.mk (ZFSet.pair (positiveRealName top.val nu.val) top.val.val) ∈ S :=
      (SetUniverse.ext hnu).symm ▸ Y.property
    have hcS := (elementary_pair_components_mem S _ _ hpS).1
    let C : S := ⟨⟨positiveRealName top.val nu.val⟩,hcS⟩
    obtain ⟨V,hVK,hVC⟩ := (normalizationFiber_retained f normalizationIndex T topS K C).mp
      ⟨nu.val,nu.property,_hFnorm top.val nu.val⟩
    let NC : S := ⟨⟨positiveRealName top.val V.val.value⟩,hpos top V⟩
    have hNC : NC = C := by
      apply Subtype.ext
      apply SetUniverse.ext
      exact (_hFnorm top.val V.val.value).symm.trans hVC
    have hV : collapseElement e V ∈ collapseElement e K :=
      (collapseElement_mem_iff e V K).mpr hVK
    refine ⟨⟨collapseElement e V,hV⟩,?_⟩
    have hYpair : Y.val.value = ZFSet.pair NC.val.value topS.val.value := by
      rw [hNC]
      exact hnu.symm
    have hCY := collapseElement_pair e NC topS Y hYpair
    rw [hNorm V] at hCY
    exact hCY.symm.trans hz
  · rintro ⟨nu,hnu⟩
    obtain ⟨V,hVK,hV⟩ := (mem_collapseElement e K nu.val).mp nu.property
    let NC : S := ⟨⟨positiveRealName top.val V.val.value⟩,hpos top V⟩
    let Y : S := ⟨⟨ZFSet.pair NC.val.value topS.val.value⟩,elementary_pair_mem S NC topS⟩
    refine ⟨Y,?_,?_⟩
    · exact (mem_codedFamilyName top.val.val
        (fun x : K.val.value => positiveRealName top.val x.val) Y.val.value).mpr
        ⟨⟨V.val.value,hVK⟩,rfl⟩
    · rw [collapseElement_pair e NC topS Y rfl,hNorm V,hV]
      exact hnu

/-- Actual original operators for checks, positive normalization and the whole
real family. The fourth branch is used at index3 in the constructed ground. -/
noncomputable def realCollectionNameHullFunctions (k : ℕ) (a b : ZFSet) : ZFSet := by
  classical
  exact match k with
  | 0 => codedCheck a b
  | 1 => codedUncheck a b
  | 2 => if ha : a ∈ P then positiveRealName (⟨a,ha⟩ : CodedCondition P) b else ∅
  | _ => if ha : a ∈ P then realCollectionName (⟨a,ha⟩ : CodedCondition P) b else ∅

/-- The precise index of an actual extra operator in the moving-ZFC expansion. -/
theorem movingZfcHullFunctions_extra (extra : ℕ → ZFSet → ZFSet → ZFSet) (k : ℕ) :
    movingZfcHullFunctions (P := P) extra (4*k+3) = extra k := by
  have he : 4*k+3 = 2*(2*k+1)+1 := by omega
  rw [he,movingZfcHullFunctions,operatorHullFunctions_odd,movingZfcExtraFunctions_odd]


end TuringJump.Models.SetForcing
