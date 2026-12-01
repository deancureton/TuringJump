module

public import TuringJump.Models.Elementary.FunctionClosure
public import TuringJump.Models.SetForcing.GenericExtension
public import TuringJump.Models.Collapse.Pairs

/-! Actual checked-name closure for constructed transitive models. The inverse
of checking is an ordinary total set function, included in the elementary hull
along with checking before collapse. -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language

theorem mem_codedCheck (top x q : ZFSet) :
    q ∈ codedCheck top x ↔ ∃ y ∈ x, ZFSet.pair (codedCheck top y) top = q := by
  have he : codedCheck top x = ZFSet.range
      (fun y : x => ZFSet.pair (codedCheck top y.val) top) :=
    WellFounded.fix_eq _ _ _
  rw [he,ZFSet.mem_range]
  exact ⟨fun ⟨y,hy⟩ => ⟨y.val,y.property,hy⟩,fun ⟨y,hy,hq⟩ => ⟨⟨y,hy⟩,hq⟩⟩

theorem codedCheck_injective (top : ZFSet) : Function.Injective (codedCheck top) := by
  intro x y h
  have he := congrArg (codedNameEval Set.univ) h
  simpa only [codedNameEval_codedCheck Set.univ top (Set.mem_univ top)] using he

noncomputable def codedUncheck (top : ZFSet) : ZFSet → ZFSet :=
  Function.invFun (codedCheck top)

@[simp] theorem codedUncheck_check (top x : ZFSet) :
    codedUncheck top (codedCheck top x) = x :=
  Function.leftInverse_invFun (codedCheck_injective top) x

/-- The collapse evaluated on an actual original submodel element. -/
noncomputable def collapseElement
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S) (x : S) : ZFSet :=
  modelCollapse e (e.symm x)

theorem mem_collapseElement
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (x : S) (z : ZFSet) : z ∈ collapseElement e x ↔
      ∃ y : S, y.val.value ∈ x.val.value ∧ collapseElement e y = z := by
  rw [collapseElement,mem_modelCollapse]
  constructor
  · rintro ⟨k,hk,hz⟩
    exact ⟨e k,by simpa only [natRelation,e.apply_symm_apply] using hk,
      by simpa only [collapseElement,e.symm_apply_apply] using hz⟩
  · rintro ⟨y,hy,hz⟩
    exact ⟨e.symm y,by simpa only [natRelation,e.apply_symm_apply] using hy,hz⟩

@[simp] theorem collapseElement_mem_iff
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S) (x y : S) :
    collapseElement e x ∈ collapseElement e y ↔ x.val.value ∈ y.val.value := by
  simp only [collapseElement,modelCollapse_mem_iff,natRelation,e.apply_symm_apply]


/-- The actual hull also contains the canonical generic names. All three
operations are supplied as concrete functions to the checked closure construction. -/
theorem exists_countable_name_closed_elementarySubmodel (p : Set ZFSet) (hp : p.Countable) :
    ∃ S : membershipLanguage.ElementarySubstructure SetUniverse,
      seed p ⊆ S ∧ (S : Set SetUniverse).Countable ∧
      (∀ top x : S, SetUniverse.mk (codedCheck top.val.value x.val.value) ∈ S) ∧
      (∀ top x : S, SetUniverse.mk (codedUncheck top.val.value x.val.value) ∈ S) ∧
      ∀ top x : S, SetUniverse.mk (codedGenericName top.val.value x.val.value) ∈ S := by
  let f : ℕ → ZFSet → ZFSet → ZFSet
    | 0 => codedCheck
    | 1 => codedUncheck
    | _ => codedGenericName
  obtain ⟨S,hs,hc,hf⟩ := exists_countable_function_closed_elementarySubmodel p hp f
  exact ⟨S,hs,hc,hf 0,hf 1,hf 2⟩

theorem collapseElement_pair
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (x y p : S) (hp : p.val.value = ZFSet.pair x.val.value y.val.value) :
    collapseElement e p = ZFSet.pair (collapseElement e x) (collapseElement e y) := by
  apply modelCollapse_pair e (e.symm x) (e.symm y) (e.symm p)
  simpa only [e.apply_symm_apply] using hp

/-- Checking commutes with the actual collapse when forward and inverse
checking have been included in the original elementary hull. -/
theorem collapseElement_check
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (hcheck : ∀ top x : S, SetUniverse.mk (codedCheck top.val.value x.val.value) ∈ S)
    (huncheck : ∀ top x : S, SetUniverse.mk (codedUncheck top.val.value x.val.value) ∈ S)
    (top x : S) :
    collapseElement e ⟨⟨codedCheck top.val.value x.val.value⟩,hcheck top x⟩ =
      codedCheck (collapseElement e top) (collapseElement e x) := by
  have hf (i : ℕ) :
      collapseElement e ⟨⟨codedCheck top.val.value (e i).val.value⟩,hcheck top (e i)⟩ =
        codedCheck (collapseElement e top) (collapseElement e (e i)) := by
    induction i using (natRelation_wellFounded e).induction with
    | h i ih =>
      apply ZFSet.ext
      intro z
      rw [mem_collapseElement,mem_codedCheck]
      constructor
      · rintro ⟨q,hq,hz⟩
        obtain ⟨y,hy,he⟩ := (mem_codedCheck top.val.value (e i).val.value q.val.value).mp hq
        have hp : SetUniverse.mk (ZFSet.pair (codedCheck top.val.value y) top.val.value) ∈ S :=
          (SetUniverse.ext he).symm ▸ q.property
        have hc := (elementary_pair_components_mem S _ _ hp).1
        let cy : S := ⟨⟨codedCheck top.val.value y⟩,hc⟩
        have hyS : SetUniverse.mk y ∈ S := by
          simpa only [cy,codedUncheck_check] using huncheck top cy
        let Y : S := ⟨⟨y⟩,hyS⟩
        have hrel : natRelation e (e.symm Y) i := by
          simpa only [natRelation,e.apply_symm_apply] using hy
        have hY := ih (e.symm Y) hrel
        have hY' : collapseElement e cy = codedCheck (collapseElement e top) (collapseElement e Y) := by
          simpa only [e.apply_symm_apply,cy,Y] using hY
        refine ⟨collapseElement e Y,(collapseElement_mem_iff e Y (e i)).mpr hy,?_⟩
        have hq' := collapseElement_pair e cy top q he.symm
        rw [hY'] at hq'
        exact hq'.symm.trans hz
      · rintro ⟨y,hy,hz⟩
        obtain ⟨Y,hY,he⟩ := (mem_collapseElement e (e i) y).mp hy
        let CY : S := ⟨⟨codedCheck top.val.value Y.val.value⟩,hcheck top Y⟩
        let q : S := ⟨⟨ZFSet.pair CY.val.value top.val.value⟩,elementary_pair_mem S CY top⟩
        have hrel : natRelation e (e.symm Y) i := by
          simpa only [natRelation,e.apply_symm_apply] using hY
        have hc : collapseElement e CY = codedCheck (collapseElement e top) (collapseElement e Y) := by
          simpa only [CY,e.apply_symm_apply] using ih (e.symm Y) hrel
        refine ⟨q,(mem_codedCheck _ _ _).mpr ⟨Y.val.value,hY,rfl⟩,?_⟩
        rw [collapseElement_pair e CY top q rfl,hc,he]
        exact hz
  simpa only [e.apply_symm_apply] using hf (e.symm x)

theorem mem_codedGenericName (top P q : ZFSet) :
    q ∈ codedGenericName top P ↔ ∃ p ∈ P, ZFSet.pair (codedCheck top p) p = q := by
  rw [codedGenericName,ZFSet.mem_range]
  exact ⟨fun ⟨p,hp⟩ => ⟨p.val,p.property,hp⟩,fun ⟨p,hp,hq⟩ => ⟨⟨p,hp⟩,hq⟩⟩

theorem collapseElement_genericName
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (hcheck : ∀ top x : S, SetUniverse.mk (codedCheck top.val.value x.val.value) ∈ S)
    (huncheck : ∀ top x : S, SetUniverse.mk (codedUncheck top.val.value x.val.value) ∈ S)
    (hname : ∀ top x : S, SetUniverse.mk (codedGenericName top.val.value x.val.value) ∈ S)
    (top P : S) :
    collapseElement e ⟨⟨codedGenericName top.val.value P.val.value⟩,hname top P⟩ =
      codedGenericName (collapseElement e top) (collapseElement e P) := by
  apply ZFSet.ext
  intro z
  rw [mem_collapseElement,mem_codedGenericName]
  constructor
  · rintro ⟨q,hq,hz⟩
    obtain ⟨p,hp,he⟩ := (mem_codedGenericName top.val.value P.val.value q.val.value).mp hq
    have hqS : SetUniverse.mk (ZFSet.pair (codedCheck top.val.value p) p) ∈ S :=
      (SetUniverse.ext he).symm ▸ q.property
    have hpS := (elementary_pair_components_mem S _ _ hqS).2
    let pS : S := ⟨⟨p⟩,hpS⟩
    let cpS : S := ⟨⟨codedCheck top.val.value p⟩,hcheck top pS⟩
    refine ⟨collapseElement e pS,(collapseElement_mem_iff e pS P).mpr hp,?_⟩
    have hc := collapseElement_check e hcheck huncheck top pS
    have hq' := collapseElement_pair e cpS pS q he.symm
    rw [hc] at hq'
    exact hq'.symm.trans hz
  · rintro ⟨p,hp,hz⟩
    obtain ⟨pS,hpS,he⟩ := (mem_collapseElement e P p).mp hp
    let cpS : S := ⟨⟨codedCheck top.val.value pS.val.value⟩,hcheck top pS⟩
    let q : S := ⟨⟨ZFSet.pair cpS.val.value pS.val.value⟩,elementary_pair_mem S cpS pS⟩
    refine ⟨q,(mem_codedGenericName _ _ _).mpr ⟨pS.val.value,hpS,rfl⟩,?_⟩
    rw [collapseElement_pair e cpS pS q rfl,collapseElement_check e hcheck huncheck top pS,he]
    exact hz

/-- Both name operations are closed in the actual transitive collapse. -/
theorem transitiveModelSet_name_closed
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (hcheck : ∀ top x : S, SetUniverse.mk (codedCheck top.val.value x.val.value) ∈ S)
    (huncheck : ∀ top x : S, SetUniverse.mk (codedUncheck top.val.value x.val.value) ∈ S)
    (hname : ∀ top x : S, SetUniverse.mk (codedGenericName top.val.value x.val.value) ∈ S)
    (top x : ZFSet) (htop : top ∈ transitiveModelSet e) (hx : x ∈ transitiveModelSet e) :
    codedCheck top x ∈ transitiveModelSet e ∧ codedGenericName top x ∈ transitiveModelSet e := by
  obtain ⟨i,hi⟩ := (mem_collapseRange _ _).mp htop
  obtain ⟨j,hj⟩ := (mem_collapseRange _ _).mp hx
  have hi' : collapseElement e (e i) = top := by simpa [collapseElement,modelCollapse] using hi
  have hj' : collapseElement e (e j) = x := by simpa [collapseElement,modelCollapse] using hj
  constructor
  · exact (mem_collapseRange _ _).mpr
      ⟨e.symm ⟨⟨codedCheck (e i).val.value (e j).val.value⟩,hcheck (e i) (e j)⟩,
        (collapseElement_check e hcheck huncheck (e i) (e j)).trans (by rw [hi',hj'])⟩
  · exact (mem_collapseRange _ _).mpr
      ⟨e.symm ⟨⟨codedGenericName (e i).val.value (e j).val.value⟩,hname (e i) (e j)⟩,
        (collapseElement_genericName e hcheck huncheck hname (e i) (e j)).trans (by rw [hi',hj'])⟩


end TuringJump.Models
