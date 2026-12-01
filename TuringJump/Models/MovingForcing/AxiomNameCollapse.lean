module

public import TuringJump.Models.MovingForcing.LogicalCollapse
public import TuringJump.Models.SetForcing.AxiomNameFunctions

/-! Actual Separation and Power Set name transport when the original poset
moves through collapse. Original operator outputs are retained; their native
meaning is proved, not assumed. All original conditions may be absent off-hull. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.SetForcing
open FirstOrder FirstOrder.Language

variable {P : ZFSet.{0}} [Preorder (CodedCondition P)]

private def labelWitnessClause : expandedMembershipLanguage.BoundedFormula Empty 5 :=
  ((CodedCohen.clauseMem 5 3) ⊓
    ((CodedCohen.clausePairMem 0 1 5) ⊓ (CodedCohen.clausePairMem 4 2 5))).ex

private def labelWitnessFormula : expandedMembershipLanguage.Formula (Fin 5) :=
  labelWitnessClause.toFormula.relabel (Sum.elim Empty.elim id)

private theorem labelWitnessFormula_realize {A : Type*}
    [expandedMembershipLanguage.Structure A] (v : Fin 5 → A) :
    labelWitnessFormula.Realize v ↔ labelWitnessClause.Realize Empty.elim v := by
  simp only [labelWitnessFormula,Formula.realize_relabel,BoundedFormula.realize_toFormula]
  have h : ((v ∘ Sum.elim Empty.elim id) ∘ Sum.inl) = (Empty.elim : Empty → A) :=
    funext fun i => Empty.elim i
  rw [h]
  rfl

/-- Actual elementarity retains the extension-label witness, which need not
be the particular original off-hull witness supplied by the name definition. -/
private theorem exists_hull_extension_label
    (R : ℕ → ZFSet → ZFSet → ZFSet → Prop)
    (f : ℕ → ZFSet → ZFSet → ZFSet) :
    letI := membershipExpansionStructure R f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (_hPS : SetUniverse.mk P ∈ expandedMembershipReduct T)
      (_hOS : SetUniverse.mk (forcingOrderTable (P := P)) ∈ expandedMembershipReduct T)
      (sigma rho : expandedMembershipReduct T)
      (q : HullCondition (expandedMembershipReduct T) P)
      (r : CodedCondition P)
      (_hr : ZFSet.pair rho.val.value r.val ∈ sigma.val.value) (_hqr : q.val ≤ r),
      ∃ r' : HullCondition (expandedMembershipReduct T) P,
        ZFSet.pair rho.val.value r'.val.val ∈ sigma.val.value ∧ q ≤ r' := by
  let := membershipExpansionStructure R f
  intro T hPS hOS sigma rho q r hr hqr
  let := expandedMembershipReductStructure T
  let v : Fin 5 → expandedMembershipReduct T :=
    ![sigma,rho,hullConditionElement q,⟨⟨P⟩,hPS⟩,⟨⟨forcingOrderTable (P := P)⟩,hOS⟩]
  have he : labelWitnessFormula.Realize (fun i => (v i).val) ↔ labelWitnessFormula.Realize v :=
    expandedMembershipReduct_map_formula T labelWitnessFormula v
  rw [labelWitnessFormula_realize,labelWitnessFormula_realize] at he
  have ha : labelWitnessClause.Realize Empty.elim (fun i => (v i).val) := by
    simp only [labelWitnessClause,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      CodedCohen.clauseMem_realize,CodedCohen.clausePairMem_realize]
    exact ⟨⟨r.val⟩,r.mem,hr,(pair_mem_forcingOrderTable q.val r).mpr hqr⟩
  have hh := he.mp ha
  simp only [labelWitnessClause,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    CodedCohen.hull_clauseMem_realize,CodedCohen.hull_clausePairMem_realize] at hh
  obtain ⟨r',hr',hpair,horder⟩ := hh
  exact ⟨⟨⟨r'.val.value,hr'⟩,r'.property⟩,hpair,
    (pair_mem_forcingOrderTable q.val ⟨r'.val.value,hr'⟩).mp horder⟩

/-- The actual original separation name collapses to the actual native
separation name on the moved poset and original collapsed valuation. -/
theorem collapseElement_separationName_moving
    (f : ℕ → ZFSet → ZFSet → ZFSet)
    (hfPair : ∀ a b, f 0 a b = ZFSet.pair a b) :
    letI := membershipExpansionStructure (logicalClausePredicates (P := P)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T)
      (_hn : ∀ k, finiteOrdinal k ∈ expandedMembershipReduct T)
      (hPS : SetUniverse.mk P ∈ expandedMembershipReduct T)
      (_hOS : SetUniverse.mk (forcingOrderTable (P := P)) ∈ expandedMembershipReduct T)
      {n} (phi : CodedCohen.Formula (n+1)) (v : Fin n → expandedMembershipReduct T)
      (sigma W : expandedMembershipReduct T)
      (_hW : W.val.value = separationName (P := P) Set.univ phi
        (fun i => (v i).val.value) sigma.val.value),
      let Pcode : expandedMembershipReduct T := ⟨⟨P⟩,hPS⟩
      letI := movingConditionPreorder e Pcode
      collapseElement e W = separationName (P := collapseElement e Pcode)
        {x | x ∈ transitiveModelSet e} phi (fun i => collapseElement e (v i))
          (collapseElement e sigma) := by
  let := membershipExpansionStructure (logicalClausePredicates (P := P)) f
  intro T e hn hPS hOS n phi v sigma W hW
  let S := expandedMembershipReduct T
  let Pcode : S := ⟨⟨P⟩,hPS⟩
  let := movingConditionPreorder e Pcode
  let L := movingConditionOrderIso e Pcode
  have hL (q : HullCondition S P) : L q = movingConditionEquiv e Pcode q := rfl
  have hforce (rho : S) (q : HullCondition S P) :
      Forces Set.univ phi (Fin.snoc (fun i => (v i).val.value) rho.val.value) q.val ↔
        Forces {x | x ∈ transitiveModelSet e} phi
          (Fin.snoc (fun i => collapseElement e (v i)) (collapseElement e rho)) (L q) := by
    rw [hL q]
    simpa only [Pcode,← Function.comp_def,Fin.comp_snoc] using
      logicalForcing_moving_collapse f hfPair T e hn hPS hOS phi (Fin.snoc v rho) q
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨Z,hZ,hcollapse⟩ := (mem_collapseElement e W z).mp hz
    rw [hW] at hZ
    obtain ⟨_,rho,q,hpair,r,hr,hqr,hphi⟩ := ZFSet.mem_sep.mp hZ
    have hparts := elementary_pair_components_mem S rho q.val
      ((SetUniverse.ext hpair).symm ▸ Z.property)
    let Rho : S := ⟨⟨rho⟩,hparts.1⟩
    let Q : HullCondition S P := ⟨q,hparts.2⟩
    obtain ⟨R,hr',hqr'⟩ := exists_hull_extension_label
      (logicalClausePredicates (P := P)) f T hPS hOS sigma Rho Q r hr hqr
    have hzpair : collapseElement e Z = ZFSet.pair (collapseElement e Rho) (L Q).val :=
      collapseElement_pair e Rho (hullConditionElement Q) Z hpair
    rw [← hcollapse,hzpair]
    apply (pair_mem_separationName (P := collapseElement e Pcode) _ phi _ _ _ (L Q)).mpr
    exact ⟨L R,(pair_movingCondition_mem_collapseElement_iff e Pcode Rho sigma R).mpr hr',
      L.monotone hqr',(hforce Rho Q).mp hphi⟩
  · intro hz
    obtain ⟨_,rho,q,rfl,r,hr,hqr,hphi⟩ := ZFSet.mem_sep.mp hz
    obtain ⟨Rho,hRho,hr'⟩ := pair_movingCondition_mem_collapseElement_lift e Pcode sigma r hr
    let Q := L.symm q
    let R := L.symm r
    have hq : L Q = q := L.apply_symm_apply q
    rw [← hRho,← hq] at hphi ⊢
    apply (pair_movingCondition_mem_collapseElement_iff e Pcode Rho W Q).mpr
    rw [hW]
    apply (pair_mem_separationName (P := P) _ phi _ _ _ Q.val).mpr
    exact ⟨R.val,hr',L.symm.monotone hqr,(hforce Rho Q).mpr hphi⟩

/-- The actual original bounded powerset name collapses to the actual native
powerset name. This uses no assumed native candidate/name membership. -/
theorem collapseElement_powersetName_moving
    (f : ℕ → ZFSet → ZFSet → ZFSet)
    (hfPair : ∀ a b, f 0 a b = ZFSet.pair a b) :
    letI := membershipExpansionStructure (logicalClausePredicates (P := P)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T)
      (_hn : ∀ k, finiteOrdinal k ∈ expandedMembershipReduct T)
      (hPS : SetUniverse.mk P ∈ expandedMembershipReduct T)
      (_hOS : SetUniverse.mk (forcingOrderTable (P := P)) ∈ expandedMembershipReduct T)
      (C sigma W : expandedMembershipReduct T)
      (_hW : W.val.value = powersetName (P := P) Set.univ C.val.value sigma.val.value),
      let Pcode : expandedMembershipReduct T := ⟨⟨P⟩,hPS⟩
      letI := movingConditionPreorder e Pcode
      collapseElement e W = powersetName (P := collapseElement e Pcode)
        {x | x ∈ transitiveModelSet e} (collapseElement e C) (collapseElement e sigma) := by
  let := membershipExpansionStructure (logicalClausePredicates (P := P)) f
  intro T e hn hPS hOS C sigma W hW
  let S := expandedMembershipReduct T
  let Pcode : S := ⟨⟨P⟩,hPS⟩
  let := movingConditionPreorder e Pcode
  let L := movingConditionOrderIso e Pcode
  have hL (q : HullCondition S P) : L q = movingConditionEquiv e Pcode q := rfl
  have hforce (nu : S) (p : HullCondition S P) :
      Forces Set.univ CodedCohen.subsetFormula ![nu.val.value,sigma.val.value] p.val ↔
        Forces {x | x ∈ transitiveModelSet e} CodedCohen.subsetFormula
          ![collapseElement e nu,collapseElement e sigma] (L p) := by
    have hv : (fun i => ((![nu,sigma] : Fin 2 → S) i).val.value) =
        ![nu.val.value,sigma.val.value] := by funext i; fin_cases i <;> rfl
    have hc : (fun i => collapseElement e ((![nu,sigma] : Fin 2 → S) i)) =
        ![collapseElement e nu,collapseElement e sigma] := by funext i; fin_cases i <;> rfl
    simpa only [hL,Pcode,hv,hc] using
      logicalForcing_moving_collapse f hfPair T e hn hPS hOS CodedCohen.subsetFormula ![nu,sigma] p
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨Z,hZ,rfl⟩ := (mem_collapseElement e W z).mp hz
    have hZorig := hZ
    rw [hW,powersetName,ZFSet.mem_sep] at hZ
    obtain ⟨_,nu,p,he,hphi⟩ := hZ
    have hparts := elementary_pair_components_mem S nu p.val
      ((SetUniverse.ext he).symm ▸ Z.property)
    let Nu : S := ⟨⟨nu⟩,hparts.1⟩
    let Q : HullCondition S P := ⟨p,hparts.2⟩
    have hentry : ZFSet.pair nu p.val ∈ W.val.value := he ▸ hZorig
    have hmem := (pair_mem_powersetName (P := P) Set.univ C.val.value sigma.val.value nu p).mp
      (hW ▸ hentry)
    have hcollapse : collapseElement e Z = ZFSet.pair (collapseElement e Nu) (L Q).val :=
      collapseElement_pair e Nu (hullConditionElement Q) Z he
    rw [hcollapse,pair_mem_powersetName]
    exact ⟨(collapseElement_mem_iff e Nu C).mpr hmem.1,(hforce Nu Q).mp hphi⟩
  · intro hz
    obtain ⟨hb,nu,p,rfl,hphi⟩ := ZFSet.mem_sep.mp hz
    have hmem := (pair_mem_powersetName (P := collapseElement e Pcode) _
      (collapseElement e C) (collapseElement e sigma) nu p).mp
        (ZFSet.mem_sep.mpr ⟨hb,nu,p,rfl,hphi⟩)
    obtain ⟨Nu,hNu,rfl⟩ := (mem_collapseElement e C nu).mp hmem.1
    let Q := L.symm p
    have hp : L Q = p := L.apply_symm_apply p
    rw [← hp] at hphi ⊢
    apply (pair_movingCondition_mem_collapseElement_iff e Pcode Nu W Q).mpr
    rw [hW,pair_mem_powersetName]
    exact ⟨hNu,(hforce Nu Q).mpr hphi⟩

/-- Original concrete axiom-name family closure yields all native Separation
and Power Set name memberships in the same actual moved-poset ground. -/
theorem axiomNameClosure_moving_of_hull
    (f : ℕ → ZFSet → ZFSet → ZFSet)
    (hfPair : ∀ a b, f 0 a b = ZFSet.pair a b) :
    letI := membershipExpansionStructure (logicalClausePredicates (P := P)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T)
      (_hn : ∀ k, finiteOrdinal k ∈ expandedMembershipReduct T)
      (hPS : SetUniverse.mk P ∈ expandedMembershipReduct T)
      (_hOS : SetUniverse.mk (forcingOrderTable (P := P)) ∈ expandedMembershipReduct T)
      (_hAx : ∀ k (a b : expandedMembershipReduct T),
        SetUniverse.mk (axiomNameFunctions (P := P) k a.val.value b.val.value) ∈ expandedMembershipReduct T),
      let Pcode : expandedMembershipReduct T := ⟨⟨P⟩,hPS⟩
      letI := movingConditionPreorder e Pcode
      (∀ {n} (phi : CodedCohen.Formula (n+1)) (v : Fin n → ZFSet),
        (∀ i, v i ∈ transitiveModelSet e) → ∀ sigma ∈ transitiveModelSet e,
          separationName (P := collapseElement e Pcode) {x | x ∈ transitiveModelSet e}
            phi v sigma ∈ transitiveModelSet e) ∧
      (∀ C ∈ transitiveModelSet e, ∀ sigma ∈ transitiveModelSet e,
        powersetName (P := collapseElement e Pcode) {x | x ∈ transitiveModelSet e}
          C sigma ∈ transitiveModelSet e) := by
  let := membershipExpansionStructure (logicalClausePredicates (P := P)) f
  intro T e hn hPS hOS hAx
  let S := expandedMembershipReduct T
  let Pcode : S := ⟨⟨P⟩,hPS⟩
  let := movingConditionPreorder e Pcode
  have hlift (x : ZFSet) (hx : x ∈ transitiveModelSet e) :
      ∃ X : S, collapseElement e X = x := by
    obtain ⟨i,hi⟩ := (mem_collapseRange _ _).mp hx
    exact ⟨e i,by simpa only [collapseElement,e.symm_apply_apply,modelCollapse] using hi⟩
  have himage (X : S) : collapseElement e X ∈ transitiveModelSet e :=
    (mem_collapseRange _ _).mpr ⟨e.symm X,rfl⟩
  constructor
  · intro n phi v hv sigma hsigma
    let V : Fin n → S := fun i => (hlift (v i) (hv i)).choose
    have hV : (fun i => collapseElement e (V i)) = v :=
      funext fun i => (hlift (v i) (hv i)).choose_spec
    obtain ⟨Sig,hSig⟩ := hlift sigma hsigma
    let c := CodedCohen.valuationCodeHull S hn V
    have hw : SetUniverse.mk (separationName (P := P) Set.univ phi
        (fun i => (V i).val.value) Sig.val.value) ∈ S := by
      simpa only [c,CodedCohen.valuationCodeHull_value,axiomNameFunctions_separation] using
        hAx (Encodable.encode (⟨n+1,phi⟩ : Σ n, CodedCohen.Formula n)+1) c Sig
    let W : S := ⟨⟨separationName (P := P) Set.univ phi
      (fun i => (V i).val.value) Sig.val.value⟩,hw⟩
    have h := himage W
    rw [collapseElement_separationName_moving f hfPair T e hn hPS hOS phi V Sig W rfl,hV,hSig] at h
    exact h
  · intro C hC sigma hsigma
    obtain ⟨Can,hCan⟩ := hlift C hC
    obtain ⟨Sig,hSig⟩ := hlift sigma hsigma
    let W : S := ⟨⟨powersetName (P := P) Set.univ Can.val.value Sig.val.value⟩,hAx 0 Can Sig⟩
    have h := himage W
    rw [collapseElement_powersetName_moving f hfPair T e hn hPS hOS Can Sig W rfl,hCan,hSig] at h
    exact h

end TuringJump.Models.SetForcing
