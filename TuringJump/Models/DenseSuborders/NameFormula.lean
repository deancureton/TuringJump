module

import TuringJump.Models.ZF.Transitive

public import TuringJump.Models.DenseSuborders.NameTransport

/-! Literal membership formulas for the actual dense name recursion.
The relation parameter is arbitrary; no recursion closure is assumed. -/

@[expose] public section
namespace TuringJump.Models.DenseNameRecursion
open FirstOrder FirstOrder.Language


/-- Four witnesses parse an entry and select a target from the retained relation. -/
noncomputable def entryFormula {α : Type} (g V R e z : α) :
    membershipLanguage.Formula α :=
  (pairObjectFormula (Sum.inr (0 : Fin 4)) (Sum.inr 1) (Sum.inl e) ⊓
    (memFormula (Sum.inr 2) (Sum.inl V) ⊓
    (selectionFormula (Sum.inl g) (Sum.inr 0) (Sum.inr 2) ⊓
    (selectionFormula (Sum.inl R) (Sum.inr 1) (Sum.inr 3) ⊓
      pairObjectFormula (Sum.inr 2) (Sum.inr 3) (Sum.inl z))))).iExs (Fin 4)

theorem entryFormula_model_iff {M : ZFSet} (hM : M.IsTransitive)
    (_hZF : membershipSetStructure M ⊨ membershipZFTheory)
    {α : Type} (g V R e z : α) (v : α → membershipSetStructure M) :
    (entryFormula g V R e z).Realize v ↔
      Entry (v g).val.value (v V).val.value (v R).val.value (v e).val.value (v z).val.value := by
  simp only [entryFormula,Formula.realize_inf,Formula.realize_iExs,
    pairObjectFormula_model hM,ZFPrimitiveOracleGraphs.memFormula_model,
    selectionFormula_model hM]
  constructor
  · rintro ⟨w,he,hV,hg,hR,hz⟩
    exact ⟨(w 0).val.value,(w 1).val.value,(w 2).val.value,(w 3).val.value,he,hV,hg,hR,hz⟩
  · rintro ⟨child,label,value,target,he,hV,hg,hR,hz⟩
    have heM : ZFSet.pair child label ∈ M :=
      he ▸ (show (v e).val.value ∈ M from (v e).property)
    have hRM : ZFSet.pair label target ∈ M := hM _ (v R).property hR
    let w : Fin 4 → membershipSetStructure M :=
      ![⟨⟨child⟩,(ZFSet.IsTransitive.pair_mem hM heM).1⟩,
        ⟨⟨label⟩,(ZFSet.IsTransitive.pair_mem hM heM).2⟩,
        ⟨⟨value⟩,hM _ (v V).property hV⟩,
        ⟨⟨target⟩,(ZFSet.IsTransitive.pair_mem hM hRM).2⟩]
    exact ⟨w,he,hV,hg,hR,hz⟩

private theorem Entry.output_mem {M g V R e z : ZFSet}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hV : V ∈ M) (hR : R ∈ M) (_he : e ∈ M) (h : Entry g V R e z) : z ∈ M := by
  obtain ⟨child,label,value,target,_,hv,_,hr,rfl⟩ := h
  exact ZFSetClosure.pair_mem hM hZF (hM _ hV hv)
    (ZFSet.IsTransitive.pair_mem hM (hM _ hR hr)).2

/-- Literal finite local recursive equation, on all raw entries. -/
noncomputable def stepFormula {α : Type} (g V R x y : α) :
    membershipLanguage.Formula α :=
  let body : membershipLanguage.Formula (α ⊕ Unit) :=
    (memFormula (Sum.inr ()) (Sum.inl y)).iff
      ((memFormula (Sum.inr ()) (Sum.inl (Sum.inl x)) ⊓
        entryFormula (Sum.inl (Sum.inl g)) (Sum.inl (Sum.inl V))
          (Sum.inl (Sum.inl R)) (Sum.inr ()) (Sum.inl (Sum.inr ()))).iExs Unit)
  body.iAlls Unit

theorem stepFormula_model_iff {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    {α : Type} (g V R x y : α) (v : α → membershipSetStructure M) :
    (stepFormula g V R x y).Realize v ↔
      Step (v g).val.value (v V).val.value (v R).val.value (v x).val.value (v y).val.value := by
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
        Entry.output_mem hM hZF (v V).property (v R).property heM hEntry⟩
      exact (h (fun _ => Z)).mpr ⟨fun _ => E,he,hEntry⟩
  · intro h z
    exact (h (z ()).val.value).trans
      ⟨fun ⟨e,he,hEntry⟩ => ⟨fun _ => ⟨⟨e⟩,hM _ (v x).property he⟩,he,hEntry⟩,
        fun ⟨e,he,hEntry⟩ => ⟨(e ()).val.value,he,hEntry⟩⟩


/-- Fixed finite typed recursion-graph AST, slots domain,R,graph,valuebound. -/
noncomputable def graphFormula : membershipLanguage.Formula (Fin 4) :=
  InternalBoundedNatRecursion.test CheckNameRecursion.totalTest id ⊓
  (InternalBoundedNatRecursion.test CheckNameRecursion.typedTest id ⊓
    (((memFormula (Sum.inr 0) (Sum.inl 0) ⊓ memFormula (Sum.inr 1) (Sum.inl 3)) ⊓
       selectionFormula (Sum.inl 2) (Sum.inr 0) (Sum.inr 1)).imp
      (stepFormula (Sum.inl 2) (Sum.inl 3) (Sum.inl 1) (Sum.inr 0) (Sum.inr 1))).iAlls (Fin 2))

theorem graphFormula_model_iff {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (v : Fin 4 → membershipSetStructure M) :
    graphFormula.Realize v ↔
      GraphSpec (v 0).val.value (v 2).val.value (v 3).val.value (v 1).val.value := by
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


end TuringJump.Models.DenseNameRecursion
