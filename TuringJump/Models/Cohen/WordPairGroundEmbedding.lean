module

public import TuringJump.Cohen.WordPairDenseEmbedding
public import TuringJump.Models.Insertion.AdaptiveInsertionCodedForcing
public import TuringJump.Models.ZF.ArithmeticCohenDenseCodes

/-! Literal finite natural Cohen graphs and the numerical word-pair suborder.
The condition family is constructed in the original ZF ground by Separation. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.WordPairCohenGroundEmbedding
open FirstOrder FirstOrder.Language SetForcing SetForcing.DenseSuborder
open IndexedCohen IndexedCohen.Coding CohenInsertion.AdaptiveResidual ZFPrimitiveOracleGraphs

noncomputable def natCohenConditionSet : ZFSet.{0} := columnDenseCode Set.univ

@[simp] theorem mem_natCohenConditionSet (c : ZFSet.{0}) :
    c ∈ natCohenConditionSet ↔ ∃ p : Condition ℕ, natConditionCode p = c := by
  simp [natCohenConditionSet]

/-- The actual family of all finite graphs belongs to the same original model. -/
theorem natCohenConditionSet_mem_zf {M : ZFSet.{0}} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M) :
    natCohenConditionSet ∈ M := by
  obtain ⟨U,hU,hbound⟩ := exists_natConditionCode_bound_zf hM hZF hw
  let params : Fin 4 → membershipSetStructure M :=
    ![⟨⟨U⟩,hU⟩,⟨omega,hw⟩,
      ⟨finiteOrdinal 0,hM _ hw (finiteOrdinal_mem_omega 0)⟩,
      ⟨finiteOrdinal 1,hM _ hw (finiteOrdinal_mem_omega 1)⟩]
  let phi : membershipLanguage.Formula (Fin 4 ⊕ Unit) :=
    finiteBinaryConditionFormula (Sum.inl 1) (Sum.inr ()) (Sum.inl 2) (Sum.inl 3)
  have hsem (x : membershipSetStructure M) :
      phi.Realize (Sum.elim params (fun _ => x)) ↔ x.val.value ∈ natCohenConditionSet := by
    rw [mem_natCohenConditionSet]
    exact (finiteBinaryConditionFormula_iff hM _ _ _ _ _ rfl rfl rfl).trans
      (by simp only [Sum.elim_inr, eq_comm])
  have hs := ZFSetClosure.sep_mem hM hZF phi params
    (fun c => c ∈ natCohenConditionSet) hsem
  have he : ZFSet.sep (fun c => c ∈ natCohenConditionSet) U = natCohenConditionSet := by
    ext c
    rw [ZFSet.mem_sep]
    constructor
    · exact And.right
    · intro hc
      obtain ⟨p,rfl⟩ := (mem_natCohenConditionSet c).mp hc
      exact ⟨hbound p,hc⟩
  exact he ▸ hs

/-- The literal graph code loses no finite partial assignment. -/
theorem natConditionCode_injective : Function.Injective (natConditionCode : Condition ℕ → ZFSet.{0}) := by
  intro p q he
  apply Condition.ext
  apply Finset.ext
  rintro ⟨n,b⟩
  change p.Mem n b ↔ q.Mem n b
  rw [← pair_mem_natConditionCode, ← pair_mem_natConditionCode,he]

/-- Every member is decoded from its actual finite graph, including the empty graph. -/
noncomputable def natConditionEquiv : Condition ℕ ≃ CodedCondition natCohenConditionSet :=
  Equiv.ofBijective
    (fun p => ⟨natConditionCode p,(mem_natCohenConditionSet _).mpr ⟨p,rfl⟩⟩)
    ⟨by intro p q h; exact natConditionCode_injective (congrArg CodedCondition.val h),
     by intro c; obtain ⟨p,hp⟩ := (mem_natCohenConditionSet _).mp c.mem
        exact ⟨p,CodedCondition.ext hp⟩⟩


@[instance_reducible] noncomputable def natCohenPreorder :
    Preorder (CodedCondition natCohenConditionSet) := Preorder.lift natConditionEquiv.symm

noncomputable def natConditionOrderIso :
    letI := natCohenPreorder
    Condition ℕ ≃o CodedCondition natCohenConditionSet := by
  letI := natCohenPreorder
  exact { natConditionEquiv with
    map_rel_iff' := by
      intro p q
      change natConditionEquiv.symm (natConditionEquiv p) ≤
        natConditionEquiv.symm (natConditionEquiv q) ↔ p ≤ q
      simp only [Equiv.symm_apply_apply] }

theorem natConditionCode_subset_iff (p q : Condition ℕ) :
    (∀ z ∈ natConditionCode q, z ∈ natConditionCode p) ↔ p ≤ q := by
  rw [Condition.le_iff]
  constructor
  · intro h n b hb
    exact (pair_mem_natConditionCode p n b).mp (h _ ((pair_mem_natConditionCode q n b).mpr hb))
  · intro h z hz
    obtain ⟨e,rfl⟩ := ZFSet.mem_range.mp hz
    exact (pair_mem_natConditionCode p _ _).mpr (h _ _ e.property)

theorem natCohen_le_iff (p q : CodedCondition natCohenConditionSet) :
    letI := natCohenPreorder
    p ≤ q ↔ ∀ z ∈ q.val, z ∈ p.val := by
  let := natCohenPreorder
  obtain ⟨p,rfl⟩ := natConditionEquiv.surjective p
  obtain ⟨q,rfl⟩ := natConditionEquiv.surjective q
  exact natConditionOrderIso.le_iff_le.trans (natConditionCode_subset_iff p q).symm

private noncomputable def graphOrderFormula : membershipLanguage.Formula (Fin 2 ⊕ Unit) :=
  let p : ((Fin 2 ⊕ Unit) ⊕ Unit) ⊕ Unit := Sum.inl (Sum.inr ())
  let q : ((Fin 2 ⊕ Unit) ⊕ Unit) ⊕ Unit := Sum.inr ()
  let P : ((Fin 2 ⊕ Unit) ⊕ Unit) ⊕ Unit := Sum.inl (Sum.inl (Sum.inl 1))
  let x : ((Fin 2 ⊕ Unit) ⊕ Unit) ⊕ Unit := Sum.inl (Sum.inl (Sum.inr ()))
  (memFormula (Sum.inr ()) (Sum.inl (Sum.inl 1)) ⊓
    (memFormula q P ⊓ pairObjectFormula p q x ⊓ subsetFormula q p).iExs Unit).iExs Unit

private theorem graphOrderFormula_model {M : ZFSet.{0}} (hM : M.IsTransitive)
    (params : Fin 2 → membershipSetStructure M) (x : membershipSetStructure M) :
    graphOrderFormula.Realize (Sum.elim params (fun _ => x)) ↔
      ∃ p ∈ (params 1).val.value, ∃ q ∈ (params 1).val.value,
        x.val.value = ZFSet.pair p q ∧ ∀ z ∈ q, z ∈ p := by
  simp only [graphOrderFormula,Formula.realize_iExs,Formula.realize_inf,
    memFormula_model,pairObjectFormula_model hM,subsetFormula,Formula.realize_iAlls,
    Formula.realize_imp,Sum.elim_inl,Sum.elim_inr]
  constructor
  · rintro ⟨p,hp,q,⟨hq,he⟩,hsub⟩
    refine ⟨(p ()).val.value,hp,(q ()).val.value,hq,he,?_⟩
    intro z hz
    exact hsub (fun _ => ⟨⟨z⟩,hM _ (q ()).property hz⟩) hz
  · rintro ⟨p,hp,q,hq,he,hsub⟩
    let pm : Unit → membershipSetStructure M := fun _ => ⟨⟨p⟩,hM _ (params 1).property hp⟩
    let qm : Unit → membershipSetStructure M := fun _ => ⟨⟨q⟩,hM _ (params 1).property hq⟩
    exact ⟨pm,hp,qm,⟨hq,he⟩,fun z hz => hsub _ hz⟩

/-- The actual reverse-inclusion order table is retained by the original ground. -/
theorem natCohenOrderTable_mem_zf {M : ZFSet.{0}} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M) :
    letI := natCohenPreorder
    forcingOrderTable (P := natCohenConditionSet) ∈ M := by
  let := natCohenPreorder
  have hP := natCohenConditionSet_mem_zf hM hZF hw
  let params : Fin 2 → membershipSetStructure M :=
    ![⟨⟨ZFSet.prod natCohenConditionSet natCohenConditionSet⟩,
      ZFSetClosure.prod_mem hM hZF hP hP⟩,⟨⟨natCohenConditionSet⟩,hP⟩]
  have hsem (x : membershipSetStructure M) :
      graphOrderFormula.Realize (Sum.elim params (fun _ => x)) ↔
        ∃ p q : CodedCondition natCohenConditionSet,
          x.val.value = ZFSet.pair p.val q.val ∧ p ≤ q := by
    rw [graphOrderFormula_model hM]
    constructor
    · rintro ⟨p,hp,q,hq,he,hsub⟩
      exact ⟨⟨p,hp⟩,⟨q,hq⟩,he,(natCohen_le_iff _ _).mpr hsub⟩
    · rintro ⟨p,q,he,hle⟩
      exact ⟨p.val,p.mem,q.val,q.mem,he,(natCohen_le_iff _ _).mp hle⟩
  exact ZFSetClosure.sep_mem hM hZF graphOrderFormula params _ hsem

/-- The literal numeral decoding, with the original word-extension order. -/
noncomputable def pairConditionOrderIso :
    letI := AdaptiveInsertionCodedForcing.pairPreorder
    PairCodeCondition ≃o CodedCondition AdaptiveInsertionCodedForcing.pairSet := by
  letI := AdaptiveInsertionCodedForcing.pairPreorder
  exact @AdaptiveInsertionCodedForcing.numeralConditionOrderIso
    {n | CanonicalWordPairCode n} (inferInstance : PartialOrder PairCodeCondition).toPreorder



/-- The actual set-code image of any natural Cohen filter. -/
noncomputable def natCohenPFilter (F : Order.PFilter (Condition ℕ)) :
    letI := natCohenPreorder
    Order.PFilter (CodedCondition natCohenConditionSet) := by
  letI := natCohenPreorder
  exact Order.IsPFilter.toPFilter (Order.IsPFilter.of_def
    (F := {p | natConditionOrderIso.symm p ∈ F})
    (by obtain ⟨p,hp⟩ := F.nonempty
        exact ⟨natConditionOrderIso p,by simpa using hp⟩)
    (by intro p hp q hq
        obtain ⟨r,hr,hrp,hrq⟩ := F.directed _ hp _ hq
        exact ⟨natConditionOrderIso r,by simpa using hr,
          by simpa using natConditionOrderIso.monotone hrp,
          by simpa using natConditionOrderIso.monotone hrq⟩)
    (by intro p q hpq hp
        exact Order.PFilter.mem_of_le (natConditionOrderIso.symm.monotone hpq) hp))

@[simp] theorem mem_natCohenPFilter (F : Order.PFilter (Condition ℕ)) (p : Condition ℕ) :
    letI := natCohenPreorder
    natConditionOrderIso p ∈ natCohenPFilter F ↔ p ∈ F := by
  let := natCohenPreorder
  change natConditionOrderIso.symm (natConditionOrderIso p) ∈ F ↔ _
  rw [OrderIso.symm_apply_apply]


end TuringJump.Models.WordPairCohenGroundEmbedding
