module

import TuringJump.Models.ZF.Transitive

public import TuringJump.Models.Products.ProductNameEval
public import TuringJump.Models.ZF.ForcingSeparationPowerset

/-! Actual product relabeling of all raw forcing names in original ZF models.
Malformed non-pair entries are preserved verbatim, exactly as relabelName. -/

@[expose] public section
namespace TuringJump.Models.ProductNameRecursion
open FirstOrder FirstOrder.Language

/-- false gives (label,top); true gives (top,label). -/
def labelMap (flip : Bool) (top label : ZFSet) : ZFSet :=
  if flip then ZFSet.pair top label else ZFSet.pair label top

noncomputable def liftedName (flip : Bool) (top x : ZFSet) : ZFSet :=
  relabelName (labelMap flip top) x

/-- Parsed entries use the recursive child graph; non-pair junk is unchanged. -/
def Entry (g V : ZFSet) (flip : Bool) (top e z : ZFSet) : Prop :=
  (∃ child label value, e = ZFSet.pair child label ∧ value ∈ V ∧
    ZFSet.pair child value ∈ g ∧ z = ZFSet.pair value (labelMap flip top label)) ∨
  (z = e ∧ ¬ ∃ child label, ZFSet.pair child label = e)

def Step (g V : ZFSet) (flip : Bool) (top x y : ZFSet) : Prop :=
  ∀ z, z ∈ y ↔ ∃ e ∈ x, Entry g V flip top e z

def GraphSpec (A g V : ZFSet) (flip : Bool) (top : ZFSet) : Prop :=
  (∀ x ∈ A, ∃ y ∈ V, ZFSet.pair x y ∈ g) ∧
  (∀ x ∈ A, ∀ y ∈ V, ZFSet.pair x y ∈ g → Step g V flip top x y) ∧
  g ⊆ ZFSet.prod A V


theorem value_eq_liftedName {A g V : ZFSet} {flip : Bool} {top : ZFSet}
    (hA : A.IsTransitive) (hg : GraphSpec A g V flip top)
    {x y : ZFSet} (hx : x ∈ A) (hy : y ∈ V) (hxy : ZFSet.pair x y ∈ g) :
    y = liftedName flip top x := by
  have h : ∀ x ∈ A, ∀ y ∈ V, ZFSet.pair x y ∈ g → y = liftedName flip top x := by
    intro x
    induction x using codeSubname_wf.induction with
    | h x ih =>
      intro hx y hy hp
      apply ZFSet.ext
      intro z
      rw [hg.2.1 x hx y hy hp z,liftedName,mem_relabelName]
      constructor
      · rintro ⟨e,he,hEntry⟩
        rcases hEntry with ⟨child,label,value,rfl,hv,hcv,rfl⟩ | ⟨rfl,hjunk⟩
        · have hcA := ZFSet.IsTransitive.fst_mem_of_pair_mem_mem hA hx he
          have hc := ih child ⟨label,he⟩ hcA value hv hcv
          exact Or.inl ⟨child,label,he,by rw [hc]; rfl⟩
        · exact Or.inr ⟨he,hjunk⟩
      · rintro (⟨child,label,he,hz⟩ | ⟨hz,hjunk⟩)
        · have hcA := ZFSet.IsTransitive.fst_mem_of_pair_mem_mem hA hx he
          obtain ⟨value,hv,hcv⟩ := hg.1 child hcA
          have hc := ih child ⟨label,he⟩ hcA value hv hcv
          exact ⟨ZFSet.pair child label,he,Or.inl
            ⟨child,label,value,rfl,hv,hcv,by rw [hc]; exact hz.symm⟩⟩
        · exact ⟨z,hz,Or.inr ⟨rfl,hjunk⟩⟩
  exact h x hx y hy hxy

noncomputable def graph (flip : Bool) (top A : ZFSet) : ZFSet :=
  ZFSet.range (fun x : A => ZFSet.pair x.val (liftedName flip top x.val))
noncomputable def values (flip : Bool) (top A : ZFSet) : ZFSet :=
  ZFSet.range (fun x : A => liftedName flip top x.val)

theorem pair_mem_graph (flip : Bool) (top A x y : ZFSet) :
    ZFSet.pair x y ∈ graph flip top A ↔ x ∈ A ∧ y = liftedName flip top x := by
  rw [graph,ZFSet.mem_range]
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨hx,hy⟩ := ZFSet.pair_inj.mp hu
    exact ⟨hx ▸ u.property,by rw [← hx]; exact hy.symm⟩
  · rintro ⟨hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩

theorem graph_spec {A : ZFSet} (hA : A.IsTransitive) (flip : Bool) (top : ZFSet) :
    GraphSpec A (graph flip top A) (values flip top A) flip top := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    exact ⟨liftedName flip top x,ZFSet.mem_range.mpr ⟨⟨x,hx⟩,rfl⟩,
      (pair_mem_graph flip top A x _).mpr ⟨hx,rfl⟩⟩
  · intro x hx y _ hxy z
    obtain ⟨_,rfl⟩ := (pair_mem_graph flip top A x y).mp hxy
    rw [liftedName,mem_relabelName]
    constructor
    · rintro (⟨child,label,he,hz⟩ | ⟨hz,hjunk⟩)
      · have hcA := ZFSet.IsTransitive.fst_mem_of_pair_mem_mem hA hx he
        exact ⟨ZFSet.pair child label,he,Or.inl
          ⟨child,label,liftedName flip top child,rfl,
            ZFSet.mem_range.mpr ⟨⟨child,hcA⟩,rfl⟩,
            (pair_mem_graph flip top A child _).mpr ⟨hcA,rfl⟩,hz.symm⟩⟩
      · exact ⟨z,hz,Or.inr ⟨rfl,hjunk⟩⟩
    · rintro ⟨e,he,hEntry⟩
      rcases hEntry with ⟨child,label,value,rfl,hv,hcv,rfl⟩ | ⟨rfl,hjunk⟩
      · obtain ⟨_,rfl⟩ := (pair_mem_graph flip top A child value).mp hcv
        exact Or.inl ⟨child,label,he,rfl⟩
      · exact Or.inr ⟨he,hjunk⟩
  · intro z hz
    obtain ⟨x,rfl⟩ := ZFSet.mem_range.mp hz
    exact ZFSet.pair_mem_prod.mpr ⟨x.property,ZFSet.mem_range.mpr ⟨x,rfl⟩⟩

theorem GraphSpec.eq_graph {A g V : ZFSet} {flip : Bool} {top : ZFSet}
    (hA : A.IsTransitive) (hg : GraphSpec A g V flip top) : g = graph flip top A := by
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨x,hx,y,hy,rfl⟩ := ZFSet.mem_prod.mp (hg.2.2 hz)
    exact (pair_mem_graph flip top A x y).mpr ⟨hx,value_eq_liftedName hA hg hx hy hz⟩
  · intro hz
    obtain ⟨x,rfl⟩ := ZFSet.mem_range.mp hz
    obtain ⟨y,hy,hxy⟩ := hg.1 x.val x.property
    exact value_eq_liftedName hA hg x.property hy hxy ▸ hxy



private theorem labelMap_mem_zf {M top label : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (htop : top ∈ M) (hl : label ∈ M) (flip : Bool) : labelMap flip top label ∈ M := by
  cases flip
  · exact ZFSetClosure.pair_mem hM hZF hl htop
  · exact ZFSetClosure.pair_mem hM hZF htop hl

noncomputable def labelFormula {α : Type} (flip : Bool) (top label out : α) :
    membershipLanguage.Formula α :=
  if flip then pairObjectFormula top label out else pairObjectFormula label top out

private theorem labelFormula_model {M : ZFSet} (hM : M.IsTransitive)
    {α : Type} (flip : Bool) (top label out : α) (v : α → membershipSetStructure M) :
    (labelFormula flip top label out).Realize v ↔
      (v out).val.value = labelMap flip (v top).val.value (v label).val.value := by
  cases flip <;> simp only [labelFormula,labelMap,Bool.false_eq_true,ite_false,ite_true,
    pairObjectFormula_model hM]

noncomputable def notPairFormula {α : Type} (e : α) : membershipLanguage.Formula α :=
  ((pairObjectFormula (Sum.inr (0 : Fin 2)) (Sum.inr 1) (Sum.inl e)).iExs (Fin 2)).not

private theorem notPairFormula_model {M : ZFSet} (hM : M.IsTransitive)
    {α : Type} (e : α) (v : α → membershipSetStructure M) :
    (notPairFormula e).Realize v ↔ ¬ ∃ child label, ZFSet.pair child label = (v e).val.value := by
  simp only [notPairFormula,Formula.realize_not,Formula.realize_iExs,
    pairObjectFormula_model hM]
  apply not_congr
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨(w 0).val.value,(w 1).val.value,hw.symm⟩
  · rintro ⟨child,label,he⟩
    have heM : ZFSet.pair child label ∈ M := he.symm ▸ (show (v e).val.value ∈ M from (v e).property)
    exact ⟨![⟨⟨child⟩,(ZFSet.IsTransitive.pair_mem hM heM).1⟩,⟨⟨label⟩,(ZFSet.IsTransitive.pair_mem hM heM).2⟩],he.symm⟩

/-- Fixed finite entry graph, including the original malformed-entry branch. -/
noncomputable def entryFormula {α : Type} (flip : Bool) (g V top e z : α) :
    membershipLanguage.Formula α :=
  (pairObjectFormula (Sum.inr (0 : Fin 4)) (Sum.inr 1) (Sum.inl e) ⊓
    (memFormula (Sum.inr 2) (Sum.inl V) ⊓
    (selectionFormula (Sum.inl g) (Sum.inr 0) (Sum.inr 2) ⊓
    (labelFormula flip (Sum.inl top) (Sum.inr 1) (Sum.inr 3) ⊓
      pairObjectFormula (Sum.inr 2) (Sum.inr 3) (Sum.inl z))))).iExs (Fin 4) ⊔
    ((Term.var z).equal (Term.var e) ⊓ notPairFormula e)

theorem entryFormula_model_iff {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    {α : Type} (flip : Bool) (g V top e z : α) (v : α → membershipSetStructure M) :
    (entryFormula flip g V top e z).Realize v ↔
      Entry (v g).val.value (v V).val.value flip (v top).val.value (v e).val.value (v z).val.value := by
  simp only [entryFormula,Formula.realize_sup,Formula.realize_inf,Formula.realize_iExs,
    pairObjectFormula_model hM,ZFPrimitiveOracleGraphs.memFormula_model,
    selectionFormula_model hM,labelFormula_model hM,
    Formula.realize_equal,Term.realize_var,notPairFormula_model hM]
  constructor
  · rintro (⟨w,he,hV,hg,hl,hz⟩ | ⟨he,hjunk⟩)
    · exact Or.inl ⟨(w 0).val.value,(w 1).val.value,(w 2).val.value,he,hV,hg,
        hz.trans (congrArg (ZFSet.pair (w 2).val.value) hl)⟩
    · exact Or.inr ⟨congrArg (fun x => x.val.value) he,hjunk⟩
  · rintro (⟨child,label,value,he,hV,hg,hz⟩ | ⟨he,hjunk⟩)
    · have heM : ZFSet.pair child label ∈ M := he ▸ (show (v e).val.value ∈ M from (v e).property)
      let w : Fin 4 → membershipSetStructure M :=
        ![⟨⟨child⟩,(ZFSet.IsTransitive.pair_mem hM heM).1⟩,⟨⟨label⟩,(ZFSet.IsTransitive.pair_mem hM heM).2⟩,
          ⟨⟨value⟩,hM _ (v V).property hV⟩,
          ⟨⟨labelMap flip (v top).val.value label⟩,
            labelMap_mem_zf hM hZF (v top).property (ZFSet.IsTransitive.pair_mem hM heM).2 flip⟩]
      exact Or.inl ⟨w,he,hV,hg,rfl,hz⟩
    · exact Or.inr ⟨Subtype.ext (SetUniverse.ext he),hjunk⟩

private theorem Entry.output_mem {M g V top e z : ZFSet} {flip : Bool}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hV : V ∈ M) (htop : top ∈ M) (he : e ∈ M) (h : Entry g V flip top e z) : z ∈ M := by
  rcases h with ⟨child,label,value,he,hv,_,rfl⟩ | ⟨rfl,_⟩
  · have heM : ZFSet.pair child label ∈ M := he ▸ (show e ∈ M from ‹e ∈ M›)
    exact ZFSetClosure.pair_mem hM hZF (hM _ hV hv)
      (labelMap_mem_zf hM hZF htop (ZFSet.IsTransitive.pair_mem hM heM).2 flip)
  · exact he

/-- Literal finite local recursive equation, on all raw entries. -/
noncomputable def stepFormula {α : Type} (flip : Bool) (g V top x y : α) :
    membershipLanguage.Formula α :=
  let body : membershipLanguage.Formula (α ⊕ Unit) :=
    (memFormula (Sum.inr ()) (Sum.inl y)).iff
      ((memFormula (Sum.inr ()) (Sum.inl (Sum.inl x)) ⊓
        entryFormula flip (Sum.inl (Sum.inl g)) (Sum.inl (Sum.inl V))
          (Sum.inl (Sum.inl top)) (Sum.inr ()) (Sum.inl (Sum.inr ()))).iExs Unit)
  body.iAlls Unit

theorem stepFormula_model_iff {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    {α : Type} (flip : Bool) (g V top x y : α) (v : α → membershipSetStructure M) :
    (stepFormula flip g V top x y).Realize v ↔
      Step (v g).val.value (v V).val.value flip (v top).val.value (v x).val.value (v y).val.value := by
  simp only [stepFormula,Formula.realize_iAlls,Formula.realize_iff,Formula.realize_iExs,
    Formula.realize_inf,ZFPrimitiveOracleGraphs.memFormula_model,entryFormula_model_iff hM hZF]
  constructor
  · intro h z
    constructor
    · intro hz
      let Z : membershipSetStructure M := ⟨⟨z⟩,hM _ (v y).property hz⟩
      obtain ⟨e,he,hEntry⟩ := (h (fun _ => Z)).mp hz
      exact ⟨(e ()).val.value,he,hEntry⟩
    · rintro ⟨e,he,hEntry⟩
      have heM := hM _ (v x).property he
      let E : membershipSetStructure M := ⟨⟨e⟩,heM⟩
      let Z : membershipSetStructure M := ⟨⟨z⟩,
        Entry.output_mem hM hZF (v V).property (v top).property heM hEntry⟩
      exact (h (fun _ => Z)).mpr ⟨fun _ => E,he,hEntry⟩
  · intro h z
    exact (h (z ()).val.value).trans
      ⟨fun ⟨e,he,hEntry⟩ => ⟨fun _ => ⟨⟨e⟩,hM _ (v x).property he⟩,he,hEntry⟩,
        fun ⟨e,he,hEntry⟩ => ⟨(e ()).val.value,he,hEntry⟩⟩


/-- Fixed finite typed recursion-graph AST, slots domain,top,graph,valuebound. -/
noncomputable def graphFormula (flip : Bool) : membershipLanguage.Formula (Fin 4) :=
  InternalBoundedNatRecursion.test CheckNameRecursion.totalTest id ⊓
  (InternalBoundedNatRecursion.test CheckNameRecursion.typedTest id ⊓
    (((memFormula (Sum.inr 0) (Sum.inl 0) ⊓ memFormula (Sum.inr 1) (Sum.inl 3)) ⊓
       selectionFormula (Sum.inl 2) (Sum.inr 0) (Sum.inr 1)).imp
      (stepFormula flip (Sum.inl 2) (Sum.inl 3) (Sum.inl 1) (Sum.inr 0) (Sum.inr 1))).iAlls (Fin 2))

theorem graphFormula_model_iff {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (flip : Bool) (v : Fin 4 → membershipSetStructure M) :
    (graphFormula flip).Realize v ↔
      GraphSpec (v 0).val.value (v 2).val.value (v 3).val.value flip (v 1).val.value := by
  simp only [graphFormula,Formula.realize_inf,InternalBoundedNatRecursion.realize_test hM,
    Formula.realize_iAlls,Formula.realize_imp,ZFPrimitiveOracleGraphs.memFormula_model,
    selectionFormula_model hM,stepFormula_model_iff hM hZF]
  have ht : CheckNameRecursion.totalTest.Satisfies (· ∈ ·) (fun i => (v i).val.value) ↔
      ∀ x ∈ (v 0).val.value, ∃ y ∈ (v 3).val.value,
        ZFSet.pair x y ∈ (v 2).val.value := by
    simp only [CheckNameRecursion.totalTest,DeltaZero.Satisfies,DeltaZero.satisfies_existsMem,
      DeltaZero.satisfies_pairMemTest]
    rfl
  have hj : CheckNameRecursion.typedTest.Satisfies (· ∈ ·) (fun i => (v i).val.value) ↔
      (v 2).val.value ⊆ ZFSet.prod (v 0).val.value (v 3).val.value := by
    simp only [CheckNameRecursion.typedTest,DeltaZero.Satisfies,DeltaZero.satisfies_existsMem,
      DeltaZero.satisfies_orderedPairTest]
    change (∀ z ∈ (v 2).val.value, ∃ x ∈ (v 0).val.value,
      ∃ y ∈ (v 3).val.value, z = ZFSet.pair x y) ↔ _
    constructor
    · intro h z hz
      obtain ⟨x,hx,y,hy,he⟩ := h z hz
      rw [he]
      exact ZFSet.pair_mem_prod.mpr ⟨hx,hy⟩
    · intro h z hz
      obtain ⟨x,hx,y,hy,he⟩ := ZFSet.mem_prod.mp (h hz)
      exact ⟨x,hx,y,hy,he⟩
  simp only [id_eq] at *
  rw [ht,hj]
  constructor
  · rintro ⟨ht,hj,hs⟩
    refine ⟨ht,?_,hj⟩
    intro x hx y hy hp
    exact hs ![⟨⟨x⟩,hM _ (v 0).property hx⟩,⟨⟨y⟩,hM _ (v 3).property hy⟩] ⟨⟨hx,hy⟩,hp⟩
  · rintro ⟨ht,hs,hj⟩
    refine ⟨ht,hj,?_⟩
    intro w hw
    exact hs _ hw.1.1 _ hw.1.2 hw.2


/-- Actual deterministic entry map, preserving every malformed non-pair. -/
noncomputable def entryValue (flip : Bool) (top e : ZFSet) : ZFSet := by
  classical
  exact if h : ∃ child label, ZFSet.pair child label = e then
    ZFSet.pair (liftedName flip top h.choose) (labelMap flip top h.choose_spec.choose)
  else e

private theorem entryValue_pair (flip : Bool) (top child label : ZFSet) :
    entryValue flip top (ZFSet.pair child label) =
      ZFSet.pair (liftedName flip top child) (labelMap flip top label) := by
  classical
  unfold entryValue
  split
  · rename_i h
    obtain ⟨hc,hl⟩ := ZFSet.pair_inj.mp h.choose_spec.choose_spec
    exact congrArg₂ ZFSet.pair (congrArg (liftedName flip top) hc)
      (congrArg (labelMap flip top) hl)
  · rename_i h
    exact (h ⟨child,label,rfl⟩).elim

private theorem entryValue_notpair (flip : Bool) (top e : ZFSet)
    (he : ¬ ∃ child label, ZFSet.pair child label = e) : entryValue flip top e = e := by
  classical
  unfold entryValue
  split
  · rename_i h
    exact (he h).elim
  · rfl

theorem mem_liftedName_entryValue (flip : Bool) (top x z : ZFSet) :
    z ∈ liftedName flip top x ↔ ∃ e ∈ x, entryValue flip top e = z := by
  rw [liftedName,mem_relabelName]
  constructor
  · rintro (⟨child,label,he,hz⟩ | ⟨hz,hjunk⟩)
    · exact ⟨ZFSet.pair child label,he,(entryValue_pair flip top child label).trans hz⟩
    · exact ⟨z,hz,entryValue_notpair flip top z hjunk⟩
  · rintro ⟨e,he,hz⟩
    by_cases hp : ∃ child label, ZFSet.pair child label = e
    · obtain ⟨child,label,rfl⟩ := hp
      exact Or.inl ⟨child,label,he,(entryValue_pair flip top child label).symm.trans hz⟩
    · have heq := (entryValue_notpair flip top e hp).symm.trans hz
      exact Or.inr ⟨heq ▸ he,heq ▸ hp⟩

private theorem Entry_iff_entryValue {A x e z : ZFSet} (flip : Bool) (top : ZFSet)
    (hcovered : ∀ child label, ZFSet.pair child label ∈ x → child ∈ A) (he : e ∈ x) :
    Entry (graph flip top A) (values flip top A) flip top e z ↔ z = entryValue flip top e := by
  constructor
  · rintro (⟨child,label,value,rfl,_,hg,hz⟩ | ⟨rfl,hjunk⟩)
    · obtain ⟨_,rfl⟩ := (pair_mem_graph flip top A child value).mp hg
      exact hz.trans (entryValue_pair flip top child label).symm
    · exact (entryValue_notpair flip top z hjunk).symm
  · intro hz
    by_cases hp : ∃ child label, ZFSet.pair child label = e
    · obtain ⟨child,label,rfl⟩ := hp
      have hc := hcovered child label he
      exact Or.inl ⟨child,label,liftedName flip top child,rfl,
        ZFSet.mem_range.mpr ⟨⟨child,hc⟩,rfl⟩,
        (pair_mem_graph flip top A child _).mpr ⟨hc,rfl⟩,
        hz.trans (entryValue_pair flip top child label)⟩
    · exact Or.inr ⟨hz.trans (entryValue_notpair flip top e hp),hp⟩

/-- One literal Replacement maps all original raw entries using a retained
predecessor graph. Malformed entries are mapped by the identity branch. -/
theorem liftedName_mem_of_predecessor_graph_zf {M top x A : ZFSet} (flip : Bool)
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (htop : top ∈ M) (hx : x ∈ M) (hg : graph flip top A ∈ M)
    (hcovered : ∀ child label, ZFSet.pair child label ∈ x → child ∈ A) :
    liftedName flip top x ∈ M := by
  have hV : values flip top A ∈ M := by
    have hr := DefinableSubsets.graphRange_mem_zf hM hZF hg
    have he : DefinableSubsets.graphRange (graph flip top A) = values flip top A := by
      apply ZFSet.ext
      intro y
      rw [DefinableSubsets.mem_graphRange,values,ZFSet.mem_range]
      constructor
      · rintro ⟨child,hc⟩
        obtain ⟨hc,he⟩ := (pair_mem_graph flip top A child y).mp hc
        exact ⟨⟨child,hc⟩,he.symm⟩
      · rintro ⟨child,rfl⟩
        exact ⟨child.val,(pair_mem_graph flip top A child.val _).mpr ⟨child.property,rfl⟩⟩
    exact he ▸ hr
  let params : Fin 4 → membershipSetStructure M :=
    ![⟨⟨x⟩,hx⟩,⟨⟨graph flip top A⟩,hg⟩,⟨⟨values flip top A⟩,hV⟩,⟨⟨top⟩,htop⟩]
  let phi : membershipLanguage.Formula (Fin 4 ⊕ Fin 2) :=
    entryFormula flip (Sum.inl 1) (Sum.inl 2) (Sum.inl 3) (Sum.inr 0) (Sum.inr 1)
  let f (e : x) := entryValue flip top e.val
  have hf (e : x) : f e ∈ M := by
    by_cases hp : ∃ child label, ZFSet.pair child label = e.val
    · obtain ⟨child,label,he⟩ := hp
      have heM : ZFSet.pair child label ∈ M := he.symm ▸ hM _ hx e.property
      have hc := hcovered child label (he.symm ▸ e.property)
      have hvalueM := (ZFSet.IsTransitive.pair_mem hM (hM _ hg ((pair_mem_graph flip top A child _).mpr ⟨hc,rfl⟩))).2
      dsimp only [f]
      rw [← he,entryValue_pair]
      exact ZFSetClosure.pair_mem hM hZF hvalueM
        (labelMap_mem_zf hM hZF htop (ZFSet.IsTransitive.pair_mem hM heM).2 flip)
    · dsimp only [f]
      rw [entryValue_notpair flip top e.val hp]
      exact hM _ hx e.property
  have hphi (e z : membershipSetStructure M) (he : e.val.value ∈ x) :
      phi.Realize (Sum.elim params ![e,z]) ↔ z.val.value = f ⟨e.val.value,he⟩ :=
    (entryFormula_model_iff hM hZF flip _ _ _ _ _ _).trans (Entry_iff_entryValue flip top hcovered he)
  have hr := DefinableSubsets.image_mem_zf hM hZF hx phi params rfl f hf hphi
  have he : ZFSet.range f = liftedName flip top x := by
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_range,mem_liftedName_entryValue]
    exact ⟨fun ⟨e,he⟩ => ⟨e.val,e.property,he⟩,fun ⟨e,he,hz⟩ => ⟨⟨e,he⟩,hz⟩⟩
  exact he ▸ hr

theorem graph_sUnion_range {α : Type*} [Small.{0} α]
    (flip : Bool) (top : ZFSet) (A : α → ZFSet) :
    graph flip top (ZFSet.sUnion (ZFSet.range A)) =
      ZFSet.sUnion (ZFSet.range fun i => graph flip top (A i)) := by
  apply ZFSet.ext
  intro z
  rw [graph,ZFSet.mem_range,ZFSet.mem_sUnion]
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨a,ha,hua⟩ := ZFSet.mem_sUnion.mp u.property
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp ha
    exact ⟨graph flip top (A i),ZFSet.mem_range.mpr ⟨i,rfl⟩,
      ZFSet.mem_range.mpr ⟨⟨u.val,hua⟩,hu⟩⟩
  · rintro ⟨g,hg,hz⟩
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hg
    obtain ⟨u,hu⟩ := ZFSet.mem_range.mp hz
    exact ⟨⟨u.val,ZFSet.mem_sUnion.mpr ⟨A i,ZFSet.mem_range.mpr ⟨i,rfl⟩,u.property⟩⟩,hu⟩

theorem graph_insert (flip : Bool) (top x A : ZFSet) :
    graph flip top (insert x A) = insert (ZFSet.pair x (liftedName flip top x)) (graph flip top A) := by
  apply ZFSet.ext
  intro z
  rw [graph,ZFSet.mem_range,ZFSet.mem_insert_iff]
  constructor
  · rintro ⟨u,hu⟩
    rcases ZFSet.mem_insert_iff.mp u.property with he | he
    · exact Or.inl (by rw [← hu,he])
    · exact Or.inr (ZFSet.mem_range.mpr ⟨⟨u.val,he⟩,hu⟩)
  · rintro (rfl | h)
    · exact ⟨⟨x,ZFSet.mem_insert_iff.mpr (Or.inl rfl)⟩,rfl⟩
    · obtain ⟨u,hu⟩ := ZFSet.mem_range.mp h
      exact ⟨⟨u.val,ZFSet.mem_insert_iff.mpr (Or.inr u.property)⟩,hu⟩


private theorem graphRange_graph (flip : Bool) (top A : ZFSet) :
    DefinableSubsets.graphRange (graph flip top A) = values flip top A := by
  apply ZFSet.ext
  intro y
  rw [DefinableSubsets.mem_graphRange,values,ZFSet.mem_range]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨hx,he⟩ := (pair_mem_graph flip top A x y).mp hx
    exact ⟨⟨x,hx⟩,he.symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨x.val,(pair_mem_graph flip top A x.val _).mpr ⟨x.property,rfl⟩⟩


/-- Canonical transitive domain plus a typed recursive graph; bound is existential. -/
noncomputable def childGraphFormula (flip : Bool) : membershipLanguage.Formula (Fin 3) :=
  (leastTransitiveHullFormula.relabel ![Sum.inl 1,Sum.inr 0] ⊓
    (graphFormula flip).relabel ![Sum.inr 0,Sum.inl 0,Sum.inl 2,Sum.inr 1]).iExs (Fin 2)

theorem childGraphFormula_model_iff {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (flip : Bool) (top x g : membershipSetStructure M) :
    (childGraphFormula flip).Realize ![top,x,g] ↔
      g.val.value = graph flip top.val.value (transitiveHull x.val.value) := by
  simp only [childGraphFormula,Formula.realize_iExs,Formula.realize_inf,Formula.realize_relabel]
  have ht (w : Fin 2 → membershipSetStructure M) :
      Sum.elim (![top,x,g] : Fin 3 → membershipSetStructure M) w ∘
        ![Sum.inl 1,Sum.inr 0] = ![x,w 0] := by funext i; fin_cases i <;> rfl
  have hg (w : Fin 2 → membershipSetStructure M) :
      Sum.elim (![top,x,g] : Fin 3 → membershipSetStructure M) w ∘
        ![Sum.inr 0,Sum.inl 0,Sum.inl 2,Sum.inr 1] = ![w 0,top,g,w 1] := by
    funext i; fin_cases i <;> rfl
  simp only [ht,hg,realize_leastTransitiveHullFormula hM hZF hω,graphFormula_model_iff hM hZF]
  constructor
  · rintro ⟨w,hw,hg⟩
    change GraphSpec (w 0).val.value g.val.value (w 1).val.value flip top.val.value at hg
    rw [hw] at hg
    exact hg.eq_graph (transitiveHull_isTransitive _)
  · intro hg
    have hGM : graph flip top.val.value (transitiveHull x.val.value) ∈ M := hg ▸ g.property
    have hVM : values flip top.val.value (transitiveHull x.val.value) ∈ M := by
      rw [← graphRange_graph]
      exact DefinableSubsets.graphRange_mem_zf hM hZF hGM
    let T : membershipSetStructure M := ⟨⟨transitiveHull x.val.value⟩,transitiveHull_mem_zf hM hZF hω x.property⟩
    let V : membershipSetStructure M := ⟨⟨values flip top.val.value (transitiveHull x.val.value)⟩,hVM⟩
    refine ⟨![T,V],rfl,?_⟩
    change GraphSpec (transitiveHull x.val.value) g.val.value (values flip top.val.value (transitiveHull x.val.value)) flip top.val.value
    rw [hg]
    exact graph_spec (transitiveHull_isTransitive _) flip top.val.value

/-- Actual well-founded graph construction and raw relabeling retention in
original ZF, including every malformed-entry identity branch. -/
theorem graph_and_liftedName_mem_zf {M top : ZFSet} (flip : Bool)
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (htop : top ∈ M) :
    ∀ x ∈ M, graph flip top (transitiveHull x) ∈ M ∧ liftedName flip top x ∈ M := by
  intro x
  induction x using ZFSet.mem_wf.induction with
  | h x ih =>
    intro hx
    let topM : membershipSetStructure M := ⟨⟨top⟩,htop⟩
    let params : Fin 2 → membershipSetStructure M := ![⟨⟨x⟩,hx⟩,topM]
    let phi : membershipLanguage.Formula (Fin 2 ⊕ Fin 2) :=
      (childGraphFormula flip).relabel ![Sum.inl 1,Sum.inr 0,Sum.inr 1]
    let f (u : x) := graph flip top (transitiveHull u.val)
    have hf (u : x) : f u ∈ M := (ih u.val u.property (hM _ hx u.property)).1
    have hphi (u g : membershipSetStructure M) (hu : u.val.value ∈ x) :
        phi.Realize (Sum.elim params ![u,g]) ↔ g.val.value = f ⟨u.val.value,hu⟩ := by
      dsimp only [phi]
      rw [Formula.realize_relabel]
      have he : Sum.elim params ![u,g] ∘ ![Sum.inl 1,Sum.inr 0,Sum.inr 1] = ![topM,u,g] := by
        funext i; fin_cases i <;> rfl
      rw [he]
      exact childGraphFormula_model_iff hM hZF hω flip topM u g
    have hfamily := DefinableSubsets.image_mem_zf hM hZF hx phi params rfl f hf hphi
    let A := ZFSet.sUnion (ZFSet.range fun y : x => transitiveHull y.val)
    have hg : graph flip top A ∈ M := by
      dsimp only [A]
      rw [graph_sUnion_range]
      exact ZFSetClosure.sUnion_mem hM hZF hfamily
    have hcovered (child label : ZFSet) (hp : ZFSet.pair child label ∈ x) : child ∈ A := by
      have hc := (ZFSet.IsTransitive.pair_mem (transitiveHull_isTransitive (ZFSet.pair child label))
        (mem_transitiveHull_self (ZFSet.pair child label))).1
      exact ZFSet.mem_sUnion.mpr ⟨transitiveHull (ZFSet.pair child label),
        ZFSet.mem_range.mpr ⟨⟨ZFSet.pair child label,hp⟩,rfl⟩,hc⟩
    have hname := liftedName_mem_of_predecessor_graph_zf flip hM hZF htop hx hg hcovered
    refine ⟨?_,hname⟩
    rw [transitiveHull_eq_insert,graph_insert]
    exact ZFSetClosure.insert_mem hM hZF (ZFSetClosure.pair_mem hM hZF hx hname) hg

/-- Original raw product relabeling is retained from original ZF alone. -/
theorem liftedName_mem_zf {M top x : ZFSet} (flip : Bool) (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (htop : top ∈ M) (hx : x ∈ M) : liftedName flip top x ∈ M :=
  (graph_and_liftedName_mem_zf flip hM hZF hω htop x hx).2

end ProductNameRecursion

namespace SetForcing
variable {P Q : ZFSet}

/-- The same original left product lift belongs to every original transitive
ZF carrier retaining actual omega, its anchor and its raw name. -/
theorem leftLiftName_mem_zf {M sigma : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (topQ : CodedCondition Q) (htop : topQ.val ∈ M) (hsigma : sigma ∈ M) :
    leftLiftName topQ sigma ∈ M :=
  ProductNameRecursion.liftedName_mem_zf false hM hZF hω htop hsigma

/-- The same original right product lift retains all raw malformed entries. -/
theorem rightLiftName_mem_zf {M sigma : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (topP : CodedCondition P) (htop : topP.val ∈ M) (hsigma : sigma ∈ M) :
    rightLiftName topP sigma ∈ M :=
  ProductNameRecursion.liftedName_mem_zf true hM hZF hω htop hsigma

end SetForcing
end TuringJump.Models
