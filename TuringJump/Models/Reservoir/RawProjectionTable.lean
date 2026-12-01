module

public import TuringJump.Models.Reservoir.RawColumnEmbedding
public import TuringJump.Models.Cohen.WordPairProjectionTable

/-! Literal projection tables into two raw Cohen columns, retained in the same
original transitive ZF ground. Numeric edge relations are only recognizers for
actual finite graphs, and every input is guarded by its canonical code set. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.ReservoirRawProjectionTable
open FirstOrder FirstOrder.Language SetForcing SetForcing.DenseSuborder
open IndexedCohen IndexedCohen.Coding CohenInsertion CohenInsertion.AdaptiveResidual
open CohenInsertion.Reservoir ReservoirRawColumnEmbedding WordPairCohenGroundEmbedding
open ZFNumericRelationCoding AdaptiveCohenGroundTables ZFPrimitiveOracleGraphs

/-- Exact edge equality, together with actual finite binary graph recognition. -/
noncomputable def rawGraphFormula {α : Type} (w c k z o e0 e1 : α) : membershipLanguage.Formula α :=
  finiteBinaryConditionFormula w c z o ⊓
    ((memFormula (Sum.inr ()) (Sum.inl w)).imp
      (((selectionFormula (Sum.inl c) (Sum.inr ()) (Sum.inl z)).iff
        (selectionFormula (Sum.inl e0) (Sum.inl k) (Sum.inr ()))) ⊓
       ((selectionFormula (Sum.inl c) (Sum.inr ()) (Sum.inl o)).iff
        (selectionFormula (Sum.inl e1) (Sum.inl k) (Sum.inr ()))))).iAlls Unit

theorem rawGraphFormula_iff {M : ZFSet} (hM : M.IsTransitive) {α : Type}
    (w c k z o e0 e1 : α) (v : α → membershipSetStructure M)
    (hw : (v w).val.value = omega.value)
    (hz : (v z).val.value = (finiteOrdinal 0).value)
    (ho : (v o).val.value = (finiteOrdinal 1).value)
    (g : ℕ → Condition ℕ)
    (he0 : (v e0).val.value = naturalRelationGraph (fun k n => (g k).Mem n false))
    (he1 : (v e1).val.value = naturalRelationGraph (fun k n => (g k).Mem n true))
    (n : ℕ) (hk : (v k).val.value = (finiteOrdinal n).value) :
    (rawGraphFormula w c k z o e0 e1).Realize v ↔
      (v c).val.value = natConditionCode
        (g n) := by
  simp only [rawGraphFormula,Formula.realize_inf,Formula.realize_iAlls,Formula.realize_imp,
    Formula.realize_iff,memFormula_model,selectionFormula_model hM,
    finiteBinaryConditionFormula_iff hM w c z o v hw hz ho]
  constructor
  · rintro ⟨⟨p,hp⟩,h⟩
    have hedge (i : ℕ) (b : Bool) : p.Mem i b ↔
        (g n).Mem i b := by
      let t : Unit → membershipSetStructure M := fun _ =>
        ⟨finiteOrdinal i,hM _ ((hw ▸ (v w).property)) (finiteOrdinal_mem_omega i)⟩
      have ht : (t ()).val.value ∈ (v w).val.value := hw ▸ finiteOrdinal_mem_omega i
      have hh := h t ht
      change ((ZFSet.pair (finiteOrdinal i).value (v z).val.value ∈ (v c).val.value ↔
          ZFSet.pair (v k).val.value (finiteOrdinal i).value ∈ (v e0).val.value) ∧
        (ZFSet.pair (finiteOrdinal i).value (v o).val.value ∈ (v c).val.value ↔
          ZFSet.pair (v k).val.value (finiteOrdinal i).value ∈ (v e1).val.value)) at hh
      rw [hp,hz,ho,hk,he0,he1,mem_naturalRelationGraph,mem_naturalRelationGraph] at hh
      cases b
      · exact ((pair_mem_natConditionCode p i false).symm.trans hh.1)
      · exact ((pair_mem_natConditionCode p i true).symm.trans hh.2)
    have hpq : p = g n := by
      apply le_antisymm
      · apply Condition.le_iff.mpr; intro i b hb; exact (hedge i b).mpr hb
      · apply Condition.le_iff.mpr; intro i b hb; exact (hedge i b).mp hb
    exact hp.trans (congrArg natConditionCode hpq)
  · intro hc
    refine ⟨⟨_,hc⟩,?_⟩
    intro t ht
    obtain ⟨i,hi⟩ := (mem_omega_iff (t ()).val).mp (hw ▸ ht)
    have hi' : (t ()).val.value = (finiteOrdinal i).value := congrArg SetUniverse.value hi.symm
    change (_ ↔ _) ∧ (_ ↔ _)
    simp only [Sum.elim_inl,Sum.elim_inr]
    rw [hi',hc,hz,ho,hk,he0,he1,mem_naturalRelationGraph,mem_naturalRelationGraph]
    exact ⟨(pair_mem_natConditionCode _ i false),
      (pair_mem_natConditionCode _ i true)⟩


/-- The literal graph of a guarded numerical presentation into two graphs. -/
noncomputable def twoGraphTable (A : Set ℕ) (g : ℕ → Condition ℕ × Condition ℕ) : ZFSet :=
  ZFSet.range (fun n : A => ZFSet.pair (finiteOrdinal n.val).value
    (ZFSet.pair (natConditionCode (g n.val).1) (natConditionCode (g n.val).2)))

private noncomputable def twoGraphEntryFormula : membershipLanguage.Formula (Fin 9 ⊕ Unit) :=
  (memFormula (Sum.inr 0) (Sum.inl (Sum.inl 8)) ⊓
    (pairObjectFormula (Sum.inr 1) (Sum.inr 2) (Sum.inr 3) ⊓
    (pairObjectFormula (Sum.inr 0) (Sum.inr 3) (Sum.inl (Sum.inr ())) ⊓
    (rawGraphFormula (Sum.inl (Sum.inl 1)) (Sum.inr 1) (Sum.inr 0)
      (Sum.inl (Sum.inl 2)) (Sum.inl (Sum.inl 3))
      (Sum.inl (Sum.inl 4)) (Sum.inl (Sum.inl 5)) ⊓
    rawGraphFormula (Sum.inl (Sum.inl 1)) (Sum.inr 2) (Sum.inr 0)
      (Sum.inl (Sum.inl 2)) (Sum.inl (Sum.inl 3))
      (Sum.inl (Sum.inl 6)) (Sum.inl (Sum.inl 7)))))).iExs (Fin 4)

/-- Separation using actual finite graph recognizers and constructed arithmetic
edge tables. The assumptions concern numerical decidability, never the desired
projection table or a replacement ground. -/
theorem twoGraphTable_mem_zf {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M)
    (A : Set ℕ) (hA : realSet A ∈ M) (g : ℕ → Condition ℕ × Condition ℕ)
    (hedge : ∀ (i : Fin 2) (b : Bool),
      naturalRelationGraph (fun k n => ((![(g k).1,(g k).2] i)).Mem n b) ∈ M) :
    twoGraphTable A g ∈ M := by
  obtain ⟨U,hU,hbound⟩ := exists_natConditionCode_bound_zf hM hZF hw
  have hUU := ZFSetClosure.prod_mem hM hZF hU hU
  have hB := ZFSetClosure.prod_mem hM hZF hw hUU
  let params : Fin 9 → membershipSetStructure M :=
    ![⟨⟨ZFSet.prod omega.value (ZFSet.prod U U)⟩,hB⟩,⟨omega,hw⟩,
      number hM hw 0,number hM hw 1,
      ⟨⟨naturalRelationGraph (fun k n => (g k).1.Mem n false)⟩,hedge 0 false⟩,
      ⟨⟨naturalRelationGraph (fun k n => (g k).1.Mem n true)⟩,hedge 0 true⟩,
      ⟨⟨naturalRelationGraph (fun k n => (g k).2.Mem n false)⟩,hedge 1 false⟩,
      ⟨⟨naturalRelationGraph (fun k n => (g k).2.Mem n true)⟩,hedge 1 true⟩,
      ⟨⟨realSet A⟩,hA⟩]
  have hsem (x : membershipSetStructure M) :
      twoGraphEntryFormula.Realize (Sum.elim params (fun _ => x)) ↔
        x.val.value ∈ twoGraphTable A g := by
    simp only [twoGraphEntryFormula,Formula.realize_iExs,Formula.realize_inf,
      memFormula_model,pairObjectFormula_model hM]
    constructor
    · rintro ⟨t,hk,hinner,houter,hg0,hg1⟩
      change (t 0).val.value ∈ realSet A at hk
      obtain ⟨_,n,hn,he⟩ := ZFSet.mem_sep.mp hk
      have hk' : (t 0).val.value = (finiteOrdinal n).value := he.symm
      have h0 := (rawGraphFormula_iff hM
        (Sum.inl (Sum.inl (1 : Fin 9))) (Sum.inr (1 : Fin 4)) (Sum.inr 0)
        (Sum.inl (Sum.inl 2)) (Sum.inl (Sum.inl 3))
        (Sum.inl (Sum.inl 4)) (Sum.inl (Sum.inl 5))
        (Sum.elim (Sum.elim params (fun _ : Unit => x)) t) rfl rfl rfl
        (fun k => (g k).1) rfl rfl n hk').mp hg0
      have h1 := (rawGraphFormula_iff hM
        (Sum.inl (Sum.inl (1 : Fin 9))) (Sum.inr (2 : Fin 4)) (Sum.inr 0)
        (Sum.inl (Sum.inl 2)) (Sum.inl (Sum.inl 3))
        (Sum.inl (Sum.inl 6)) (Sum.inl (Sum.inl 7))
        (Sum.elim (Sum.elim params (fun _ : Unit => x)) t) rfl rfl rfl
        (fun k => (g k).2) rfl rfl n hk').mp hg1
      change (t 1).val.value = natConditionCode (g n).1 at h0
      change (t 2).val.value = natConditionCode (g n).2 at h1
      change (t 3).val.value = ZFSet.pair (t 1).val.value (t 2).val.value at hinner
      change x.val.value = ZFSet.pair (t 0).val.value (t 3).val.value at houter
      rw [houter,hinner,hk',h0,h1]
      exact ZFSet.mem_range.mpr ⟨⟨n,hn⟩,rfl⟩
    · intro hx
      obtain ⟨n,hn⟩ := ZFSet.mem_range.mp hx
      have hc0 := natConditionCode_mem_zf hM hZF hw (g n.val).1
      have hc1 := natConditionCode_mem_zf hM hZF hw (g n.val).2
      let t : Fin 4 → membershipSetStructure M :=
        ![number hM hw n.val,
          ⟨⟨natConditionCode (g n.val).1⟩,hc0⟩,
          ⟨⟨natConditionCode (g n.val).2⟩,hc1⟩,
          ⟨⟨ZFSet.pair (natConditionCode (g n.val).1) (natConditionCode (g n.val).2)⟩,
            ZFSetClosure.pair_mem hM hZF hc0 hc1⟩]
      refine ⟨t,(finiteOrdinal_mem_realSet A n.val).mpr n.property,rfl,hn.symm,?_,?_⟩
      · exact (rawGraphFormula_iff hM
          (Sum.inl (Sum.inl (1 : Fin 9))) (Sum.inr (1 : Fin 4)) (Sum.inr 0)
          (Sum.inl (Sum.inl 2)) (Sum.inl (Sum.inl 3))
          (Sum.inl (Sum.inl 4)) (Sum.inl (Sum.inl 5))
          (Sum.elim (Sum.elim params (fun _ : Unit => x)) t) rfl rfl rfl
          (fun k => (g k).1) rfl rfl n.val rfl).mpr rfl
      · exact (rawGraphFormula_iff hM
          (Sum.inl (Sum.inl (1 : Fin 9))) (Sum.inr (2 : Fin 4)) (Sum.inr 0)
          (Sum.inl (Sum.inl 2)) (Sum.inl (Sum.inl 3))
          (Sum.inl (Sum.inl 6)) (Sum.inl (Sum.inl 7))
          (Sum.elim (Sum.elim params (fun _ : Unit => x)) t) rfl rfl rfl
          (fun k => (g k).2) rfl rfl n.val rfl).mpr rfl
  have hs := ZFSetClosure.sep_mem hM hZF twoGraphEntryFormula params
    (fun z => z ∈ twoGraphTable A g) hsem
  have he : ZFSet.sep (fun z => z ∈ twoGraphTable A g)
      (ZFSet.prod omega.value (ZFSet.prod U U)) = twoGraphTable A g := by
    ext z
    rw [ZFSet.mem_sep]
    constructor
    · exact And.right
    · intro hz
      obtain ⟨n,hn⟩ := ZFSet.mem_range.mp hz
      refine ⟨?_,hz⟩
      rw [← hn]
      exact ZFSet.mem_prod.mpr ⟨_,finiteOrdinal_mem_omega n.val,_,
        ZFSet.mem_prod.mpr ⟨_,hbound _,_,hbound _,rfl⟩,rfl⟩
  exact he ▸ hs

/-- Total readers; guards are imposed separately by `twoGraphTable`. -/
def pairGraphs (k : ℕ) : Condition ℕ × Condition ℕ :=
  (initialWordGraph (readWordPair k).1,initialWordGraph (readWordPair k).2)

def tripleGraphs (k : ℕ) : Condition ℕ × Condition ℕ :=
  (wordPairGraph (readSourceTriple k).1.1 (readSourceTriple k).1.2,
    initialWordGraph (readSourceTriple k).2)

theorem primrec_word_edges (w : ℕ → List Bool) (hw : Primrec w) (b : Bool) :
    PrimrecRel (fun k n => (initialWordGraph (w k)).Mem n b) := by
  have hp : Primrec (fun p : ℕ × ℕ => w p.1) := hw.comp Primrec.fst
  exact ((Primrec.nat_lt.comp Primrec.snd (Primrec.list_length.comp hp)).and
    (Primrec.eq.comp ((Primrec.list_getD false).comp hp Primrec.snd) (Primrec.const b))).of_eq
      (fun _ => (mem_initialWordGraph _ _ _).symm)

private theorem primrec_pairGraphs_edges (i : Fin 2) (b : Bool) :
    PrimrecRel (fun k n => (![(pairGraphs k).1,(pairGraphs k).2] i).Mem n b) := by
  fin_cases i
  · exact primrec_word_edges _ (Primrec.fst.comp primrec_readWordPair) b
  · exact primrec_word_edges _ (Primrec.snd.comp primrec_readWordPair) b

private theorem primrec_tripleGraphs_edges (i : Fin 2) (b : Bool) :
    PrimrecRel (fun k n => (![(tripleGraphs k).1,(tripleGraphs k).2] i).Mem n b) := by
  fin_cases i
  · have h := (WordPairCohenProjectionTable.primrec_edge b).comp
      (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)) Primrec.snd
    apply h.of_eq
    intro p
    exact WordPairCohenProjectionTable.edge_iff b p.1.unpair.1 p.2
  · exact primrec_word_edges _ (Primrec.snd.comp primrec_readSourceTriple) b


private theorem edgeTable_mem_of_primrec {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M)
    (R : ℕ → ℕ → Prop) (hR : PrimrecRel R) : naturalRelationGraph R ∈ M := by
  apply naturalRelationGraph_mem_of_reducible_code hM hZF hw ∅ (emptyReal_mem_of_omega_mem hM hw)
  apply reducible_of_primrecPred
  exact hR.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)

theorem pairTable_mem_zf {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M) :
    twoGraphTable {n | CanonicalWordPairCode n} pairGraphs ∈ M := by
  apply twoGraphTable_mem_zf hM hZF hw _
    (canonicalCodes_mem hM hZF hw ∅ (emptyReal_mem_of_omega_mem hM hw))
  intro i b
  exact edgeTable_mem_of_primrec hM hZF hw _ (primrec_pairGraphs_edges i b)

theorem tripleTable_mem_zf {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M) :
    twoGraphTable {n | CanonicalTripleCode n} tripleGraphs ∈ M := by
  have hA : realSet {n | CanonicalTripleCode n} ∈ M :=
    ZFOracleComputabilityClosure.reducible_realSet_mem hM hZF hw ∅ (emptyReal_mem_of_omega_mem hM hw) _
      (reducible_of_primrecPred _ ∅ primrec_canonicalTripleCode)
  apply twoGraphTable_mem_zf hM hZF hw _ hA
  intro i b
  exact edgeTable_mem_of_primrec hM hZF hw _ (primrec_tripleGraphs_edges i b)

theorem projectionTable_eq_twoGraphTable (A : Set ℕ)
    [Preorder (CodedCondition (realSet A))]
    (f : letI := rawProductPreorder
      CodedCondition (realSet A) ↪o CodedCondition rawProductSet)
    (g : ℕ → Condition ℕ × Condition ℕ)
    (hf : ∀ n : A, (f (AdaptiveInsertionCodedForcing.numeralConditionEquiv A n)).val =
      ZFSet.pair (natConditionCode (g n.val).1) (natConditionCode (g n.val).2)) :
    letI := rawProductPreorder
    projectionTable f = twoGraphTable A g := by
  let := rawProductPreorder
  ext z
  rw [projectionTable,ZFSet.mem_sep,twoGraphTable,ZFSet.mem_range]
  constructor
  · rintro ⟨_,d,rfl⟩
    obtain ⟨n,rfl⟩ := (AdaptiveInsertionCodedForcing.numeralConditionEquiv A).surjective d
    exact ⟨n,by rw [hf]; rfl⟩
  · rintro ⟨n,rfl⟩
    let d := AdaptiveInsertionCodedForcing.numeralConditionEquiv A n
    have he : ZFSet.pair (finiteOrdinal n.val).value
        (ZFSet.pair (natConditionCode (g n.val).1) (natConditionCode (g n.val).2)) =
        ZFSet.pair d.val (f d).val := by rw [hf]; rfl
    rw [he]
    exact ⟨ZFSet.mem_prod.mpr ⟨d.val,d.mem,_,(f d).mem,rfl⟩,d,rfl⟩

theorem projectionTable_pairCodedRawEmbedding :
    letI := AdaptiveInsertionCodedForcing.pairPreorder
    letI := rawProductPreorder
    projectionTable pairCodedRawEmbedding =
      twoGraphTable {n | CanonicalWordPairCode n} pairGraphs := by
  let := AdaptiveInsertionCodedForcing.pairPreorder
  let := rawProductPreorder
  let : Preorder (CodedCondition (realSet {n | CanonicalWordPairCode n})) :=
    AdaptiveInsertionCodedForcing.pairPreorder
  apply projectionTable_eq_twoGraphTable
  intro n
  change (pairCodedRawEmbedding (pairConditionOrderIso n)).val = _
  rw [pairCodedRawEmbedding_apply,rawProductOrderIso_val]
  rfl

theorem projectionTable_tripleCodedRawEmbedding :
    letI := tripleRawSourcePreorder
    letI := rawProductPreorder
    projectionTable tripleCodedRawEmbedding =
      twoGraphTable {n | CanonicalTripleCode n} tripleGraphs := by
  let := tripleRawSourcePreorder
  let := rawProductPreorder
  let : Preorder (CodedCondition (realSet {n | CanonicalTripleCode n})) :=
    ReservoirCodedForcing.triplePreorder
  apply projectionTable_eq_twoGraphTable
  intro n
  change (tripleCodedRawEmbedding (tripleConditionOrderIso n)).val = _
  rw [tripleCodedRawEmbedding_apply,rawProductOrderIso_val]
  rfl

/-- The actual target-pair projection table belongs to the original ground. -/
theorem pair_projectionTable_mem_zf {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M) :
    letI := AdaptiveInsertionCodedForcing.pairPreorder
    letI := rawProductPreorder
    projectionTable pairCodedRawEmbedding ∈ M := by
  let := AdaptiveInsertionCodedForcing.pairPreorder
  let := rawProductPreorder
  rw [projectionTable_pairCodedRawEmbedding]
  exact pairTable_mem_zf hM hZF hw

/-- The actual source-triple projection table belongs to the same ground. -/
theorem triple_projectionTable_mem_zf {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M) :
    letI := tripleRawSourcePreorder
    letI := rawProductPreorder
    projectionTable tripleCodedRawEmbedding ∈ M := by
  let := tripleRawSourcePreorder
  let := rawProductPreorder
  rw [projectionTable_tripleCodedRawEmbedding]
  exact tripleTable_mem_zf hM hZF hw

end TuringJump.Models.ReservoirRawProjectionTable
