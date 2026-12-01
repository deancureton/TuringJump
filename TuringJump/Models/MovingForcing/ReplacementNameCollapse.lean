module

public import TuringJump.Models.MovingForcing.LogicalCollapse
public import TuringJump.Models.SetForcing.FullNameFunctions

/-! Actual replacement-range names moved to the actual collapsed poset.
Simultaneous original name/condition witnesses are retained by elementarity;
no all-condition retention or native name closure is assumed. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.SetForcing
open CodedCohen (Formula valuationCode valuationCodeHull valuationCode_snoc logicalSymbol
  clauseMem clausePairMem clauseMem_realize clausePairMem_realize
  hull_clauseMem_realize hull_clausePairMem_realize)
open FirstOrder FirstOrder.Language
variable {P : ZFSet.{0}} [Preorder (CodedCondition P)]

private def replacementWitnessClause (k : ℕ) :
    expandedMembershipLanguage.BoundedFormula Empty 6 :=
  ((clauseMem 7 4 ⊓ (clausePairMem 1 6 7 ⊓ (clausePairMem 5 0 7 ⊓
    Relations.boundedFormula (L := expandedMembershipLanguage)
      (Sum.inr (⟨k, rfl⟩ : membershipExpansionLanguage.Relations 3))
      ![Term.var (Sum.inr 0),
        Term.func (Sum.inr (⟨0, rfl⟩ : membershipExpansionLanguage.Functions 2))
          ![Term.func (Sum.inr (⟨0, rfl⟩ : membershipExpansionLanguage.Functions 2))
            ![Term.var (Sum.inr 2), Term.var (Sum.inr 6)], Term.var (Sum.inr 3)],
        Term.var (Sum.inr 0)]))).ex).ex

private def replacementWitnessFormula (k : ℕ) : expandedMembershipLanguage.Formula (Fin 6) :=
  (replacementWitnessClause k).toFormula.relabel (Sum.elim Empty.elim id)

private theorem replacementWitnessFormula_realize {A : Type*}
    [expandedMembershipLanguage.Structure A] (k : ℕ) (v : Fin 6 → A) :
    (replacementWitnessFormula k).Realize v ↔
      (replacementWitnessClause k).Realize Empty.elim v := by
  simp only [replacementWitnessFormula, Formula.realize_relabel, BoundedFormula.realize_toFormula]
  have he : ((v ∘ Sum.elim Empty.elim id) ∘ Sum.inl) = (Empty.elim : Empty → A) :=
    funext fun i => Empty.elim i
  rw [he]
  rfl

private theorem replacementWitnessClause_ambient
    (f : ℕ → ZFSet → ZFSet → ZFSet) (hfPair : ∀ a b, f 0 a b = ZFSet.pair a b)
    (k : ℕ) (v : Fin 6 → SetUniverse) :
    letI := membershipExpansionStructure (logicalClausePredicates (P := P)) f
    (replacementWitnessClause k).Realize Empty.elim v ↔
      ∃ rho r : SetUniverse, r.value ∈ (v 4).value ∧
        ZFSet.pair rho.value r.value ∈ (v 1).value ∧
        ZFSet.pair (v 0).value r.value ∈ (v 5).value ∧
        (logicalClausePredicates (P := P)) k (v 0).value
          (ZFSet.pair (ZFSet.pair (v 2).value rho.value) (v 3).value) (v 0).value := by
  let := membershipExpansionStructure (logicalClausePredicates (P := P)) f
  simp only [replacementWitnessClause, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    clauseMem_realize, clausePairMem_realize]
  change (∃ rho r : SetUniverse, _ ∧ _ ∧ _ ∧
    (logicalClausePredicates (P := P)) k (v 0).value
      (f 0 (f 0 (v 2).value rho.value) (v 3).value) (v 0).value) ↔ _
  simp only [hfPair]
  rfl

private theorem replacementWitnessClause_hull
    (f : ℕ → ZFSet → ZFSet → ZFSet) (hfPair : ∀ a b, f 0 a b = ZFSet.pair a b)
    (k : ℕ) :
    letI := membershipExpansionStructure (logicalClausePredicates (P := P)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (v : Fin 6 → expandedMembershipReduct T),
    letI := expandedMembershipReductStructure T
    (replacementWitnessClause k).Realize Empty.elim v ↔
      ∃ rho r : expandedMembershipReduct T, r.val.value ∈ (v 4).val.value ∧
        ZFSet.pair rho.val.value r.val.value ∈ (v 1).val.value ∧
        ZFSet.pair (v 0).val.value r.val.value ∈ (v 5).val.value ∧
        (logicalClausePredicates (P := P)) k (v 0).val.value
          (ZFSet.pair (ZFSet.pair (v 2).val.value rho.val.value) (v 3).val.value)
          (v 0).val.value := by
  let := membershipExpansionStructure (logicalClausePredicates (P := P)) f
  intro T v
  let := expandedMembershipReductStructure T
  simp only [replacementWitnessClause, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    hull_clauseMem_realize, hull_clausePairMem_realize]
  change (∃ rho r : expandedMembershipReduct T, _ ∧ _ ∧ _ ∧
    (logicalClausePredicates (P := P)) k (v 0).val.value
      (f 0 (f 0 (v 2).val.value rho.val.value) (v 3).val.value) (v 0).val.value) ↔ _
  simp only [hfPair]
  rfl

/-- Elementarity restricts the simultaneous replacement witness, keeping the
original entry, order, and forcing predicate unchanged. -/
theorem hull_replacementWitness_moving_iff
    (f : ℕ → ZFSet → ZFSet → ZFSet) (hfPair : ∀ a b, f 0 a b = ZFSet.pair a b) :
    letI := membershipExpansionStructure (logicalClausePredicates (P := P)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (_hn : ∀ n, finiteOrdinal n ∈ expandedMembershipReduct T)
      (_hP : SetUniverse.mk P ∈ expandedMembershipReduct T)
      (_hO : SetUniverse.mk (forcingOrderTable (P := P)) ∈ expandedMembershipReduct T)
      {n} (phi : Formula (n+2)) (v : Fin n → expandedMembershipReduct T)
      (sigma nu : expandedMembershipReduct T) (q : HullCondition (expandedMembershipReduct T) P),
    (∃ rho : ZFSet, ∃ r : CodedCondition P,
      ZFSet.pair rho r.val ∈ sigma.val.value ∧ q.val ≤ r ∧
        Forces Set.univ phi (Fin.snoc (Fin.snoc (fun i => (v i).val.value) rho) nu.val.value) q.val) ↔
    ∃ rho : expandedMembershipReduct T, ∃ r : HullCondition (expandedMembershipReduct T) P,
      ZFSet.pair rho.val.value r.val.val ∈ sigma.val.value ∧ q ≤ r ∧
        Forces Set.univ phi
          (Fin.snoc (Fin.snoc (fun i => (v i).val.value) rho.val.value) nu.val.value) q.val := by
  let := membershipExpansionStructure (logicalClausePredicates (P := P)) f
  intro T hn hP hO n phi v sigma nu q
  let := expandedMembershipReductStructure T
  let a := valuationCodeHull (expandedMembershipReduct T) hn v
  let w : Fin 6 → expandedMembershipReduct T :=
    ![hullConditionElement q, sigma, a, nu, ⟨⟨P⟩,hP⟩, ⟨⟨(forcingOrderTable (P := P))⟩,hO⟩]
  have ht := expandedMembershipReduct_map_formula T (replacementWitnessFormula (logicalSymbol phi)) w
  dsimp only at ht
  simp only [replacementWitnessFormula_realize] at ht
  rw [
    replacementWitnessClause_ambient f hfPair, replacementWitnessClause_hull f hfPair] at ht
  change (∃ rho r : SetUniverse, r.value ∈ P ∧
    ZFSet.pair rho.value r.value ∈ sigma.val.value ∧
    ZFSet.pair q.val.val r.value ∈ (forcingOrderTable (P := P)) ∧
    (logicalClausePredicates (P := P)) (logicalSymbol phi) q.val.val
      (ZFSet.pair (ZFSet.pair (valuationCode (fun i => (v i).val.value)) rho.value) nu.val.value) q.val.val) ↔
    (∃ rho r : expandedMembershipReduct T, r.val.value ∈ P ∧
    ZFSet.pair rho.val.value r.val.value ∈ sigma.val.value ∧
    ZFSet.pair q.val.val r.val.value ∈ (forcingOrderTable (P := P)) ∧
    (logicalClausePredicates (P := P)) (logicalSymbol phi) q.val.val
      (ZFSet.pair (ZFSet.pair (valuationCode (fun i => (v i).val.value)) rho.val.value) nu.val.value) q.val.val) at ht
  simp_rw [← valuationCode_snoc, logicalClausePredicates_code] at ht
  constructor
  · rintro ⟨rho,r,hr,hqr,hf⟩
    obtain ⟨R,U,hU,hr',hqr',hf'⟩ := ht.mp
      ⟨⟨rho⟩,⟨r.val⟩,r.mem,hr,(pair_mem_forcingOrderTable q.val r).mpr hqr,hf⟩
    exact ⟨R,⟨⟨U.val.value,hU⟩,U.property⟩,hr',
      (pair_mem_forcingOrderTable q.val ⟨U.val.value,hU⟩).mp hqr',hf'⟩
  · rintro ⟨rho,r,hr,hqr,hf⟩
    exact ⟨rho.val.value,r.val,hr,hqr,hf⟩


/-- The actual original range name moves to the actual native range name.
Both original input-name and extension-label witnesses are retained jointly. -/
theorem collapseElement_replacementRangeName_moving
    (f : ℕ → ZFSet → ZFSet → ZFSet)
    (hfPair : ∀ a b, f 0 a b = ZFSet.pair a b) :
    letI := membershipExpansionStructure (logicalClausePredicates (P := P)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T)
      (_hn : ∀ k, finiteOrdinal k ∈ expandedMembershipReduct T)
      (hPS : SetUniverse.mk P ∈ expandedMembershipReduct T)
      (_hOS : SetUniverse.mk (forcingOrderTable (P := P)) ∈ expandedMembershipReduct T)
      {n} (phi : Formula (n+2)) (v : Fin n → expandedMembershipReduct T)
      (sigma C W : expandedMembershipReduct T)
      (_hW : W.val.value = replacementRangeName (P := P) Set.univ phi
        (fun i => (v i).val.value) sigma.val.value C.val.value),
      let Pcode : expandedMembershipReduct T := ⟨⟨P⟩,hPS⟩
      letI := movingConditionPreorder e Pcode
      collapseElement e W = replacementRangeName (P := collapseElement e Pcode)
        {x | x ∈ transitiveModelSet e} phi (fun i => collapseElement e (v i))
          (collapseElement e sigma) (collapseElement e C) := by
  let := membershipExpansionStructure (logicalClausePredicates (P := P)) f
  intro T e hn hPS hOS n phi v sigma C W hW
  let S := expandedMembershipReduct T
  let Pcode : S := ⟨⟨P⟩,hPS⟩
  let := movingConditionPreorder e Pcode
  let L := movingConditionOrderIso e Pcode
  have hL (q : HullCondition S P) : L q = movingConditionEquiv e Pcode q := rfl
  have hforce (rho nu : S) (q : HullCondition S P) :
      Forces Set.univ phi
        (Fin.snoc (Fin.snoc (fun i => (v i).val.value) rho.val.value) nu.val.value) q.val ↔
        Forces {x | x ∈ transitiveModelSet e} phi
          (Fin.snoc (Fin.snoc (fun i => collapseElement e (v i)) (collapseElement e rho))
            (collapseElement e nu)) (L q) := by
    rw [hL q]
    simpa only [Pcode,← Function.comp_def,Fin.comp_snoc] using
      logicalForcing_moving_collapse f hfPair T e hn hPS hOS phi (Fin.snoc (Fin.snoc v rho) nu) q
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨Z,hZ,rfl⟩ := (mem_collapseElement e W z).mp hz
    have hZorig := hZ
    rw [hW,replacementRangeName,ZFSet.mem_sep] at hZ
    obtain ⟨_,nu,q,he,_⟩ := hZ
    have hparts := elementary_pair_components_mem S nu q.val
      ((SetUniverse.ext he).symm ▸ Z.property)
    let Nu : S := ⟨⟨nu⟩,hparts.1⟩
    let Q : HullCondition S P := ⟨q,hparts.2⟩
    have hentry : ZFSet.pair Nu.val.value q.val ∈ W.val.value := by
      simpa only [Nu,he] using hZorig
    rw [hW,pair_mem_replacementRangeName] at hentry
    obtain ⟨Rho,R,hr,hqr,hphi⟩ :=
      (hull_replacementWitness_moving_iff f hfPair T hn hPS hOS phi v sigma Nu Q).mp hentry.2
    have hcollapse : collapseElement e Z = ZFSet.pair (collapseElement e Nu) (L Q).val :=
      collapseElement_pair e Nu (hullConditionElement Q) Z he
    rw [hcollapse,pair_mem_replacementRangeName]
    exact ⟨(collapseElement_mem_iff e Nu C).mpr hentry.1,collapseElement e Rho,L R,
      (pair_movingCondition_mem_collapseElement_iff e Pcode Rho sigma R).mpr hr,
      L.monotone hqr,(hforce Rho Nu Q).mp hphi⟩
  · intro hz
    obtain ⟨hb,nu,q,rfl,hw⟩ := ZFSet.mem_sep.mp hz
    have hentry := (pair_mem_replacementRangeName (P := collapseElement e Pcode) _ phi _ _ _ nu q).mp
      (ZFSet.mem_sep.mpr ⟨hb,nu,q,rfl,hw⟩)
    obtain ⟨Nu,hNu,rfl⟩ := (mem_collapseElement e C nu).mp hentry.1
    obtain ⟨rho,r,hr,hqr,hphi⟩ := hentry.2
    obtain ⟨Rho,hRho,hr'⟩ := pair_movingCondition_mem_collapseElement_lift e Pcode sigma r hr
    let Q := L.symm q
    let R := L.symm r
    have hq : L Q = q := L.apply_symm_apply q
    rw [← hRho] at hphi
    rw [← hq] at hphi ⊢
    apply (pair_movingCondition_mem_collapseElement_iff e Pcode Nu W Q).mpr
    rw [hW,pair_mem_replacementRangeName]
    exact ⟨hNu,Rho.val.value,R.val,hr',L.symm.monotone hqr,(hforce Rho Nu Q).mpr hphi⟩

/-- Original concrete range-name operators supply all actual native range-name
memberships on the same moved-poset ground. No desired native closure assumed. -/
theorem replacementNameClosure_moving_of_hull
    (f : ℕ → ZFSet → ZFSet → ZFSet)
    (hfPair : ∀ a b, f 0 a b = ZFSet.pair a b) :
    letI := membershipExpansionStructure (logicalClausePredicates (P := P)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T)
      (_hn : ∀ k, finiteOrdinal k ∈ expandedMembershipReduct T)
      (hPS : SetUniverse.mk P ∈ expandedMembershipReduct T)
      (_hOS : SetUniverse.mk (forcingOrderTable (P := P)) ∈ expandedMembershipReduct T)
      (_hRange : ∀ k (a b : expandedMembershipReduct T),
        SetUniverse.mk (rangeNameFunctions (P := P) k a.val.value b.val.value) ∈ expandedMembershipReduct T),
      let Pcode : expandedMembershipReduct T := ⟨⟨P⟩,hPS⟩
      letI := movingConditionPreorder e Pcode
      ∀ {n} (phi : Formula (n+2)) (v : Fin n → ZFSet),
        (∀ i, v i ∈ transitiveModelSet e) → ∀ sigma ∈ transitiveModelSet e,
        ∀ C ∈ transitiveModelSet e,
          replacementRangeName (P := collapseElement e Pcode) {x | x ∈ transitiveModelSet e}
            phi v sigma C ∈ transitiveModelSet e := by
  let := membershipExpansionStructure (logicalClausePredicates (P := P)) f
  intro T e hn hPS hOS hRange
  let S := expandedMembershipReduct T
  let Pcode : S := ⟨⟨P⟩,hPS⟩
  let := movingConditionPreorder e Pcode
  have hlift (x : ZFSet) (hx : x ∈ transitiveModelSet e) : ∃ X : S, collapseElement e X = x := by
    obtain ⟨i,hi⟩ := (mem_collapseRange _ _).mp hx
    exact ⟨e i,by simpa only [collapseElement,e.symm_apply_apply,modelCollapse] using hi⟩
  have himage (X : S) : collapseElement e X ∈ transitiveModelSet e :=
    (mem_collapseRange _ _).mpr ⟨e.symm X,rfl⟩
  dsimp only
  intro n phi v hv sigma hsigma C hC
  let V : Fin n → S := fun i => (hlift (v i) (hv i)).choose
  have hV : (fun i => collapseElement e (V i)) = v :=
    funext fun i => (hlift (v i) (hv i)).choose_spec
  obtain ⟨Sig,hSig⟩ := hlift sigma hsigma
  obtain ⟨Can,hCan⟩ := hlift C hC
  let c := valuationCodeHull S hn V
  let a : S := ⟨⟨ZFSet.pair c.val.value Sig.val.value⟩,elementary_pair_mem S c Sig⟩
  have hw : SetUniverse.mk (replacementRangeName (P := P) Set.univ phi
      (fun i => (V i).val.value) Sig.val.value Can.val.value) ∈ S := by
    simpa only [a,c,CodedCohen.valuationCodeHull_value,rangeNameFunctions_range] using
      hRange (Encodable.encode (⟨n+2,phi⟩ : Σ n, Formula n)+1) a Can
  let W : S := ⟨⟨replacementRangeName (P := P) Set.univ phi
    (fun i => (V i).val.value) Sig.val.value Can.val.value⟩,hw⟩
  have h := himage W
  rw [collapseElement_replacementRangeName_moving f hfPair T e hn hPS hOS phi V Sig Can W rfl,
    hV,hSig,hCan] at h
  exact h

end TuringJump.Models.SetForcing
