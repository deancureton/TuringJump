module

public import TuringJump.Models.IndexedCohen.ColumnNames
public import TuringJump.Models.ZF.ForcingGroundRetention
public import TuringJump.Models.SetForcing.PositiveRealNames

/-! Actual ZF retention of indexed Cohen column names from their literal
index table. No countability, fresh column or desired-name retention premise. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.IndexedCohen.Coding
open FirstOrder FirstOrder.Language
open SetForcing

/-- The genuine original index table, with actual von Neumann natural inputs. -/
noncomputable def columnIndexFunctionGraph {I : ZFSet} (j : ℕ → I) : ZFSet :=
  ZFSet.range (fun n : ℕ => ZFSet.pair (finiteOrdinal n).value (j n).val)

@[simp] theorem pair_mem_columnIndexFunctionGraph {I : ZFSet} (j : ℕ → I) (n : ℕ) (z : ZFSet) :
    ZFSet.pair (finiteOrdinal n).value z ∈ columnIndexFunctionGraph j ↔ z = (j n).val := by
  rw [columnIndexFunctionGraph,ZFSet.mem_range]
  constructor
  · rintro ⟨m,hm⟩
    obtain ⟨hn,hz⟩ := ZFSet.pair_inj.mp hm
    have he : m = n := finiteOrdinal_injective (SetUniverse.ext hn)
    exact hz.symm.trans (congrArg (fun k => (j k).val) he)
  · intro he
    exact ⟨n,by rw [he]⟩

/-- One actual finite Replacement constructs all checked natural names. -/
theorem checkedNumeralNames_mem_zf {M P : ZFSet} [Preorder (CodedCondition P)]
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hw : omega.value ∈ M) (top : CodedCondition P) (ht : top.val ∈ M) :
    checkedNumeralNames top ∈ M := by
  let params : Fin 2 → membershipSetStructure M := ![⟨omega,hw⟩,⟨⟨top.val⟩,ht⟩]
  let phi : membershipLanguage.Formula (Fin 2 ⊕ Fin 2) :=
    CheckNameRecursion.checkValueFormula.relabel ![Sum.inl 1,Sum.inr 0,Sum.inr 1]
  let f (x : omega.value) := codedCheck top.val x.val
  have hf (x : omega.value) : f x ∈ M :=
    CheckNameRecursion.codedCheck_mem_zf hM hZF hw ht (hM _ hw x.property)
  have hp (x y : membershipSetStructure M) (hx : x.val.value ∈ omega.value) :
      phi.Realize (Sum.elim params ![x,y]) ↔ y.val.value = f ⟨x.val.value,hx⟩ := by
    dsimp only [phi]
    rw [Formula.realize_relabel]
    have he : Sum.elim params ![x,y] ∘ ![Sum.inl 1,Sum.inr 0,Sum.inr 1] =
        ![params 1,x,y] := by funext i; fin_cases i <;> rfl
    rw [he,CheckNameRecursion.checkValueFormula_model_iff hM hZF hw]
    rfl
  have hr := DefinableSubsets.image_mem_zf hM hZF hw phi params rfl f hf hp
  have he : ZFSet.range f = checkedNumeralNames top := by
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_range,checkedNumeralNames,ZFSet.mem_range]
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨n,hn⟩ := (mem_omega_iff (⟨x.val⟩ : SetUniverse)).mp x.property
      exact ⟨n,by rw [← hx]; change codedCheck top.val _ = codedCheck top.val _; exact congrArg _ (congrArg SetUniverse.value hn)⟩
    · rintro ⟨n,hn⟩
      exact ⟨⟨(finiteOrdinal n).value,finiteOrdinal_mem_omega n⟩,hn⟩
  exact he ▸ hr

private noncomputable def checkAt {α : Type} (top n c : α) : membershipLanguage.Formula α :=
  CheckNameRecursion.checkValueFormula.relabel ![top,n,c]

private theorem checkAt_model {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M)
    {α : Type} (top n c : α) (v : α → membershipSetStructure M) :
    (checkAt top n c).Realize v ↔ (v c).val.value = codedCheck (v top).val.value (v n).val.value := by
  rw [checkAt,Formula.realize_relabel]
  have he : v ∘ ![top,n,c] = ![v top,v n,v c] := by funext i; fin_cases i <;> rfl
  rw [he,CheckNameRecursion.checkValueFormula_model_iff hM hZF hw]

/-- Slots: bound, checked numerals, forcing, omega, indices, index graph, top,
one. Witnesses: natural, checked natural, condition, selected coordinate. -/
private noncomputable def columnEntryFormula : membershipLanguage.Formula (Fin 8 ⊕ Unit) :=
  (memFormula (Sum.inr 0) (Sum.inl (Sum.inl 3)) ⊓
    (memFormula (Sum.inr 1) (Sum.inl (Sum.inl 1)) ⊓
    (memFormula (Sum.inr 2) (Sum.inl (Sum.inl 2)) ⊓
    (memFormula (Sum.inr 3) (Sum.inl (Sum.inl 4)) ⊓
    (checkAt (Sum.inl (Sum.inl 6)) (Sum.inr 0) (Sum.inr 1) ⊓
    (pairObjectFormula (Sum.inr 1) (Sum.inr 2) (Sum.inl (Sum.inr ())) ⊓
    (selectionFormula (Sum.inl (Sum.inl 5)) (Sum.inr 0) (Sum.inr 3) ⊓
      selectionFormula (Sum.inr 2) (Sum.inr 3) (Sum.inl (Sum.inl 7))))))))).iExs (Fin 4)

/-- The actual original column name belongs to any transitive ZF ground
retaining omega, the forcing/index sets, and the literal original index table.
No injectivity or freshness is required for name membership. -/
theorem columnName_mem_zf {M I : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M)
    (hI : I ∈ M) (hP : conditionSet I ∈ M) (j : ℕ → I)
    (hj : columnIndexFunctionGraph j ∈ M) : columnName j ∈ M := by
  let top := orderEquiv I (⊤ : Condition I)
  have ht : top.val ∈ M := hM _ hP top.mem
  have hC := checkedNumeralNames_mem_zf hM hZF hw top ht
  have hBound := ZFSetClosure.prod_mem hM hZF hC hP
  have hOne : (finiteOrdinal 1).value ∈ M := hM _ hw (finiteOrdinal_mem_omega 1)
  let params : Fin 8 → membershipSetStructure M :=
    ![⟨⟨ZFSet.prod (checkedNumeralNames top) (conditionSet I)⟩,hBound⟩,
      ⟨⟨checkedNumeralNames top⟩,hC⟩,⟨⟨conditionSet I⟩,hP⟩,⟨omega,hw⟩,
      ⟨⟨I⟩,hI⟩,⟨⟨columnIndexFunctionGraph j⟩,hj⟩,⟨⟨top.val⟩,ht⟩,⟨finiteOrdinal 1,hOne⟩]
  have hphi (x : membershipSetStructure M) :
      columnEntryFormula.Realize (Sum.elim params (fun _ => x)) ↔ x.val.value ∈ columnName j := by
    simp only [columnEntryFormula,Formula.realize_iExs,Formula.realize_inf,
      ZFPrimitiveOracleGraphs.memFormula_model,checkAt_model hM hZF hw,
      pairObjectFormula_model hM,
      selectionFormula_model hM]
    change (∃ w : Fin 4 → membershipSetStructure M,
      (w 0).val.value ∈ omega.value ∧
      (w 1).val.value ∈ checkedNumeralNames top ∧
      (w 2).val.value ∈ conditionSet I ∧ (w 3).val.value ∈ I ∧
      (w 1).val.value = codedCheck top.val (w 0).val.value ∧
      x.val.value = ZFSet.pair (w 1).val.value (w 2).val.value ∧
      ZFSet.pair (w 0).val.value (w 3).val.value ∈ columnIndexFunctionGraph j ∧
      ZFSet.pair (w 3).val.value (finiteOrdinal 1).value ∈ (w 2).val.value) ↔ _
    constructor
    · rintro ⟨w,hn,_,hp,_,hc,hx,hg,hb⟩
      obtain ⟨n,hn⟩ := (mem_omega_iff (w 0).val).mp hn
      have hn' := congrArg SetUniverse.value hn
      obtain ⟨p,hp⟩ := mem_conditionSet.mp hp
      have hi := (pair_mem_columnIndexFunctionGraph j n (w 3).val.value).mp (hn'.symm ▸ hg)
      have hb' : p.Mem (j n) true := by
        apply entryCode_mem_code.mp
        change ZFSet.pair (j n).val (bitCode true) ∈ code p
        simpa only [bitCode,Bool.toNat_true,hi,hp] using hb
      apply mem_columnName.mpr
      refine ⟨n,p,hb',?_⟩
      change ZFSet.pair (codedCheck top.val (finiteOrdinal n).value) (code p) = x.val.value
      rw [hp,hn',← hc]
      exact hx.symm
    · intro hx
      obtain ⟨n,p,hp,he⟩ := mem_columnName.mp hx
      have hn : (finiteOrdinal n).value ∈ M := hM _ hw (finiteOrdinal_mem_omega n)
      have hc : codedCheck top.val (finiteOrdinal n).value ∈ M :=
        CheckNameRecursion.codedCheck_mem_zf hM hZF hw ht hn
      have hpM : code p ∈ M := hM _ hP (mem_conditionSet.mpr ⟨p,rfl⟩)
      have hiM : (j n).val ∈ M := hM _ hI (j n).property
      refine ⟨![⟨finiteOrdinal n,hn⟩,⟨⟨codedCheck top.val (finiteOrdinal n).value⟩,hc⟩,
        ⟨⟨code p⟩,hpM⟩,⟨⟨(j n).val⟩,hiM⟩],finiteOrdinal_mem_omega n,
        ZFSet.mem_range.mpr ⟨n,rfl⟩,mem_conditionSet.mpr ⟨p,rfl⟩,(j n).property,rfl,
        he.symm,(pair_mem_columnIndexFunctionGraph j n _).mpr rfl,?_⟩
      exact (entryCode_mem_code (p := p) (x := (j n, true))).mpr hp
  have hSep := ZFSetClosure.sep_mem hM hZF columnEntryFormula params
    (fun x => x ∈ columnName j) hphi
  have he : (ZFSet.prod (checkedNumeralNames top) (conditionSet I)).sep
      (fun x => x ∈ columnName j) = columnName j := by
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_sep]
    constructor
    · exact And.right
    · intro hz
      obtain ⟨n,p,hp,he⟩ := mem_columnName.mp hz
      refine ⟨?_,hz⟩
      rw [← he]
      exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_range.mpr ⟨n,rfl⟩,
        mem_conditionSet.mpr ⟨p,rfl⟩⟩
  exact he ▸ hSep

/-- A finite natural-coordinate condition coded with actual standard numerals. -/
noncomputable def natConditionCode (p : Condition ℕ) : ZFSet :=
  ZFSet.range (fun x : p.graph =>
    ZFSet.pair (finiteOrdinal x.val.1).value (bitCode x.val.2))

@[simp] theorem pair_mem_natConditionCode (p : Condition ℕ) (n : ℕ) (b : Bool) :
    ZFSet.pair (finiteOrdinal n).value (bitCode b) ∈ natConditionCode p ↔ p.Mem n b := by
  rw [natConditionCode,ZFSet.mem_range]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨hn,hb⟩ := ZFSet.pair_inj.mp hx
    have he : x.val = (n,b) := Prod.ext
      (finiteOrdinal_injective (SetUniverse.ext hn)) (bitCode_injective hb)
    change (n,b) ∈ p.graph
    exact he ▸ x.property
  · intro h
    exact ⟨⟨(n,b),h⟩,rfl⟩

/-- Exact code of a family of actual natural-coordinate conditions. -/
noncomputable def columnDenseCode (D : Set (Condition ℕ)) : ZFSet :=
  ZFSet.range (fun q : D => natConditionCode q.val)

@[simp] theorem mem_columnDenseCode (D : Set (Condition ℕ)) (c : ZFSet) :
    c ∈ columnDenseCode D ↔ ∃ q ∈ D, natConditionCode q = c := by
  rw [columnDenseCode,ZFSet.mem_range]
  exact ⟨fun ⟨q,hq⟩ => ⟨q.val,q.property,hq⟩,fun ⟨q,hq,he⟩ => ⟨⟨q,hq⟩,he⟩⟩


/-- Parameters: forcing, indices, omega, j table, dense code, zero, one;
then the candidate condition. Bounded witnesses: coded projection, numeral,
actual selected coordinate. No global natural-condition set is quantified. -/
private def projectionTest : DeltaZero 8 :=
  .existsMem 4 (.allMem 2 (.existsMem 1
    (.and (.pairMemTest 3 9 10)
      (.and (DeltaZero.equivalenceTest (.pairMemTest 8 9 5) (.pairMemTest 7 10 5))
        (DeltaZero.equivalenceTest (.pairMemTest 8 9 6) (.pairMemTest 7 10 6))))))

private theorem satisfies_projectionTest (v : Fin 8 → ZFSet) :
    projectionTest.Satisfies (· ∈ ·) v ↔
      ∃ c ∈ v 4, ∀ n ∈ v 2, ∃ i ∈ v 1,
        ZFSet.pair n i ∈ v 3 ∧
        (ZFSet.pair n (v 5) ∈ c ↔ ZFSet.pair i (v 5) ∈ v 7) ∧
        (ZFSet.pair n (v 6) ∈ c ↔ ZFSet.pair i (v 6) ∈ v 7) := by
  simp only [projectionTest,DeltaZero.satisfies_existsMem,DeltaZero.Satisfies,
    DeltaZero.satisfies_equivalenceTest,DeltaZero.satisfies_pairMemTest]
  rfl

private theorem pair_bit_mem_code {I : ZFSet} (p : Condition I) (i : I) (b : Bool) :
    ZFSet.pair i.val (bitCode b) ∈ code p ↔ p.Mem i b :=
  entryCode_mem_code (p := p) (x := (i,b))

private theorem projectionTest_code {I : ZFSet} (j : ℕ ↪ I)
    (D : Set (Condition ℕ)) (p : Condition I) :
    projectionTest.Satisfies (· ∈ ·)
      ![conditionSet I,I,omega.value,columnIndexFunctionGraph j,columnDenseCode D,
        (finiteOrdinal 0).value,(finiteOrdinal 1).value,code p] ↔ columnProjection j p ∈ D := by
  rw [satisfies_projectionTest]
  change (∃ c ∈ columnDenseCode D, ∀ n ∈ omega.value, ∃ i ∈ I,
    ZFSet.pair n i ∈ columnIndexFunctionGraph j ∧
    (ZFSet.pair n (finiteOrdinal 0).value ∈ c ↔ ZFSet.pair i (finiteOrdinal 0).value ∈ code p) ∧
    (ZFSet.pair n (finiteOrdinal 1).value ∈ c ↔ ZFSet.pair i (finiteOrdinal 1).value ∈ code p)) ↔ _
  constructor
  · rintro ⟨c,hc,hs⟩
    obtain ⟨q,hq,hqc⟩ := (mem_columnDenseCode D c).mp hc
    have hbits (n : ℕ) (b : Bool) : q.Mem n b ↔ p.Mem (j n) b := by
      obtain ⟨i,hi,hindex,h0,h1⟩ := hs (finiteOrdinal n).value (finiteOrdinal_mem_omega n)
      have hi' := (pair_mem_columnIndexFunctionGraph j n i).mp hindex
      cases b
      · change (ZFSet.pair (finiteOrdinal n).value (bitCode false) ∈ c ↔
          ZFSet.pair i (bitCode false) ∈ code p) at h0
        rw [← hqc,hi',pair_mem_natConditionCode,pair_bit_mem_code] at h0
        exact h0
      · change (ZFSet.pair (finiteOrdinal n).value (bitCode true) ∈ c ↔
          ZFSet.pair i (bitCode true) ∈ code p) at h1
        rw [← hqc,hi',pair_mem_natConditionCode,pair_bit_mem_code] at h1
        exact h1
    have he : q = columnProjection j p := by
      apply Condition.ext
      ext ⟨n,b⟩
      exact (hbits n b).trans (mem_columnProjection j p n b).symm
    exact he ▸ hq
  · intro hp
    refine ⟨natConditionCode (columnProjection j p),(mem_columnDenseCode D _).mpr
      ⟨columnProjection j p,hp,rfl⟩,?_⟩
    intro z hz
    obtain ⟨n,hn⟩ := (mem_omega_iff (⟨z⟩ : SetUniverse)).mp hz
    have hn' : (finiteOrdinal n).value = z := congrArg SetUniverse.value hn
    rw [← hn']
    refine ⟨(j n).val,(j n).property,(pair_mem_columnIndexFunctionGraph j n _).mpr rfl,?_,?_⟩
    · change (ZFSet.pair (finiteOrdinal n).value (bitCode false) ∈ _ ↔
        ZFSet.pair (j n).val (bitCode false) ∈ _)
      rw [pair_mem_natConditionCode,pair_bit_mem_code,mem_columnProjection]
    · change (ZFSet.pair (finiteOrdinal n).value (bitCode true) ∈ _ ↔
        ZFSet.pair (j n).val (bitCode true) ∈ _)
      rw [pair_mem_natConditionCode,pair_bit_mem_code,mem_columnProjection]

/-- One bounded finite Separation constructs the original dense pullback.
Only the code of the supplied D is retained; no global natural-forcing object
or arbitrary-set Separation schema is assumed. -/
theorem columnDensePullback_mem_zf {M I : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M)
    (hI : I ∈ M) (hP : conditionSet I ∈ M) (j : ℕ ↪ I)
    (hj : columnIndexFunctionGraph j ∈ M) (D : Set (Condition ℕ))
    (hD : columnDenseCode D ∈ M) : columnDensePullback j D ∈ M := by
  let params : Fin 7 → membershipSetStructure M :=
    ![⟨⟨conditionSet I⟩,hP⟩,⟨⟨I⟩,hI⟩,⟨omega,hw⟩,⟨⟨columnIndexFunctionGraph j⟩,hj⟩,
      ⟨⟨columnDenseCode D⟩,hD⟩,⟨finiteOrdinal 0,hM _ hw (finiteOrdinal_mem_omega 0)⟩,
      ⟨finiteOrdinal 1,hM _ hw (finiteOrdinal_mem_omega 1)⟩]
  have hsep := ZFSetClosure.deltaZero_sep_mem hM hZF projectionTest params
  have he : (conditionSet I).sep (fun z => projectionTest.Satisfies
      (fun x y : SetUniverse => x.value ∈ y.value)
      (Fin.snoc (fun i => (params i).val) ⟨z⟩)) = columnDensePullback j D := by
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_sep,columnDensePullback,ZFSet.mem_sep]
    apply and_congr_right
    intro hz
    obtain ⟨p,hp⟩ := mem_conditionSet.mp hz
    rw [← hp,DeltaZero.satisfies_setUniverse]
    have hv : (fun i => (Fin.snoc (α := fun _ => SetUniverse) (fun i : Fin 7 => (params i).val) (⟨code p⟩ : SetUniverse) i).value) =
        ![conditionSet I,I,omega.value,columnIndexFunctionGraph j,columnDenseCode D,
          (finiteOrdinal 0).value,(finiteOrdinal 1).value,code p] := by
      funext i
      fin_cases i <;> rfl
    rw [hv,projectionTest_code]
    exact ⟨fun h => ⟨p,rfl,h⟩,fun ⟨q,hq,hd⟩ => code_injective hq ▸ hd⟩
  exact he ▸ hsep

/-- Pull the actual coded filter back through the existing original order
isomorphism. This introduces no genericity assumption or new forcing order. -/
noncomputable def originalConditionPFilter {I : ZFSet}
    (F : Order.PFilter (CodedCondition (conditionSet I))) : Order.PFilter (Condition I) :=
  Order.IsPFilter.toPFilter (Order.IsPFilter.of_def
    (F := {p | orderEquiv I p ∈ F})
    (by obtain ⟨p,hp⟩ := F.nonempty; exact ⟨(orderEquiv I).symm p,by simpa using hp⟩)
    (by intro p hp q hq
        obtain ⟨r,hr,hrp,hrq⟩ := F.directed _ hp _ hq
        exact ⟨(orderEquiv I).symm r,by simpa using hr,
          by simpa using (orderEquiv I).symm.monotone hrp,
          by simpa using (orderEquiv I).symm.monotone hrq⟩)
    (by intro p q hpq hp
        exact Order.PFilter.mem_of_le ((orderEquiv I).monotone hpq) hp))

@[simp] theorem mem_originalConditionPFilter {I : ZFSet}
    (F : Order.PFilter (CodedCondition (conditionSet I))) (p : Condition I) :
    p ∈ originalConditionPFilter F ↔ orderEquiv I p ∈ F := Iff.rfl

/-- Every ordinary coded generic produces the actual column filter meeting
every dense D whose literal natural-coordinate code belongs to the same ZF
model. The pullback membership and actual density are proved, not fields. -/
theorem columnPFilter_meets_dense_of_model_generic {M I : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M)
    (hI : I ∈ M) (hP : conditionSet I ∈ M) (j : ℕ ↪ I)
    (hj : columnIndexFunctionGraph j ∈ M)
    (F : Order.PFilter (CodedCondition (conditionSet I)))
    (hg : ∀ E ∈ M, CodedDense (conditionSet I) E → ∃ p ∈ F, p.val ∈ E)
    (D : Set (Condition ℕ)) (hD : columnDenseCode D ∈ M)
    (hdense : ∀ p, ∃ q ∈ D, q ≤ p) :
    ∃ q ∈ columnPFilter j (originalConditionPFilter F), q ∈ D := by
  obtain ⟨p,hp,hpD⟩ := hg (columnDensePullback j D)
    (columnDensePullback_mem_zf hM hZF hw hI hP j hj D hD)
    (columnDensePullback_dense j D hdense)
  apply columnPFilter_meets j (originalConditionPFilter F) D
  refine ⟨(orderEquiv I).symm p,?_,?_⟩
  · simpa only [mem_originalConditionPFilter,OrderIso.apply_symm_apply] using hp
  · change (orderEquiv I ((orderEquiv I).symm p)).val ∈ columnDensePullback j D
    simpa only [OrderIso.apply_symm_apply] using hpD

end TuringJump.Models.IndexedCohen.Coding
