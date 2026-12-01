module

public import TuringJump.Coding.Columns.FourPermutation
public import TuringJump.Models.ZF.IndexedCohenHalfColumns
public import TuringJump.Models.IndexedCohen.SwapTransport

/-! Re-presenting one quarter of a single whole Cohen fiber in its fixed even
half. The numerical read map has target-to-source direction; index relabeling
has the inverse direction, source-to-target. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.IndexedCohen.FiberReindexing
open TuringJump.Models.IndexedCohen.Coding TuringJump.Coding.FourColumnPermutation
open FirstOrder FirstOrder.Language SetForcing SetForcing.DenseSuborder

/-- Four disjoint subcolumns, including the third spare quarter. -/
def quarter {ι : Type*} (j : ℕ ↪ ι) (r : Fin 4) : ℕ ↪ ι where
  toFun n := j (4*n+r.val)
  inj' := by intro n m h; have := j.injective h; omega


/-- Actual index permutation; no inhabited complement is required. -/
noncomputable def indexEquiv {ι : Type*} (j : ℕ ↪ ι) (r : Fin 4) : ι ≃ ι := by
  classical
  exact Equiv.Perm.extendDomain (readEquiv r).symm (Equiv.ofInjective j j.injective)

@[simp] theorem indexEquiv_fiber {ι : Type*} (j : ℕ ↪ ι) (r : Fin 4) (n : ℕ) :
    indexEquiv j r (j n) = j ((readEquiv r).symm n) := by
  classical
  exact Equiv.Perm.extendDomain_apply_image _ (Equiv.ofInjective j j.injective) n

@[simp] theorem indexEquiv_quarter {ι : Type*} (j : ℕ ↪ ι) (r : Fin 4) (n : ℕ) :
    indexEquiv j r (quarter j r n) = j (2*n) := by
  change indexEquiv j r (j (4*n+r.val)) = _
  rw [indexEquiv_fiber,write_selected]

theorem indexEquiv_off_fiber {ι : Type*} (j : ℕ ↪ ι) (r : Fin 4) (i : ι)
    (hi : i ∉ Set.range j) : indexEquiv j r i = i := by
  classical
  exact Equiv.Perm.extendDomain_apply_not_subtype _ _ hi

/-- Rename the actual finite graph, not just the degree of its generic real. -/
noncomputable def conditionEquiv {ι : Type*} (e : ι ≃ ι) : Condition ι ≃o Condition ι where
  toFun := Condition.map e.toEmbedding
  invFun := Condition.map e.symm.toEmbedding
  left_inv p := by
    apply Condition.ext
    ext ⟨i,b⟩
    change (Condition.map _ (Condition.map _ p)).Mem i b ↔ p.Mem i b
    simp only [Condition.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨k,hk,l,hl,hp⟩; subst k; rw [← hk]; simpa using hp
    · intro h; exact ⟨e i,by simp,i,rfl,h⟩
  right_inv p := by
    apply Condition.ext
    ext ⟨i,b⟩
    change (Condition.map _ (Condition.map _ p)).Mem i b ↔ p.Mem i b
    simp only [Condition.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨k,hk,l,hl,hp⟩; subst k; rw [← hk]; simpa using hp
    · intro h; exact ⟨e.symm i,by simp,i,rfl,h⟩
  map_rel_iff' := by
    intro p q
    constructor
    · intro h
      apply Condition.le_iff.mpr
      intro i b hi
      have hh := Condition.le_iff.mp h (e i) b (Condition.mem_map.mpr ⟨i,rfl,hi⟩)
      obtain ⟨k,hk,hb⟩ := Condition.mem_map.mp hh
      exact e.injective hk ▸ hb
    · exact Condition.map_mono _

@[simp] theorem mem_conditionEquiv {ι : Type*} (e : ι ≃ ι) (p : Condition ι) (i : ι) (b : Bool) :
    (conditionEquiv e p).Mem (e i) b ↔ p.Mem i b := by
  change (Condition.map _ p).Mem (e i) b ↔ _
  simp only [Condition.mem_map,Equiv.toEmbedding_apply,Equiv.apply_eq_iff_eq]
  simp

noncomputable def codedEquiv {I : ZFSet} (j : ℕ ↪ I) (r : Fin 4) :
    CodedCondition (conditionSet I) ≃o CodedCondition (conditionSet I) :=
  (orderEquiv I).symm.trans ((conditionEquiv (indexEquiv j r)).trans (orderEquiv I))

@[simp] theorem codedEquiv_code {I : ZFSet} (j : ℕ ↪ I) (r : Fin 4) (p : Condition I) :
    codedEquiv j r (orderEquiv I p) = orderEquiv I (conditionEquiv (indexEquiv j r) p) := by
  simp [codedEquiv]

/-- Literal index graph in the original index objects. -/
noncomputable def indexGraph {I : ZFSet} (j : ℕ ↪ I) (r : Fin 4) : ZFSet :=
  ZFSet.range (fun i : I => ZFSet.pair i.val (indexEquiv j r i).val)

@[simp] theorem pair_mem_indexGraph {I : ZFSet} (j : ℕ ↪ I) (r : Fin 4) (i k : I) :
    ZFSet.pair i.val k.val ∈ indexGraph j r ↔ indexEquiv j r i = k := by
  simp only [indexGraph,ZFSet.mem_range,ZFSet.pair_inj]
  constructor
  · rintro ⟨a,ha,hb⟩
    have : a = i := Subtype.ext ha
    subst a
    exact Subtype.ext hb
  · intro h; exact ⟨i,rfl,congrArg Subtype.val h⟩



/-- Parameters: bound, indices, omega, whole graph, precomposed graph, entry. -/
private def indexTest : DeltaZero 6 :=
  .existsMem 1 (.existsMem 1 (.and (.orderedPairTest 5 6 7)
    (.not (.and
      (.not (.and (.eq 6 7) (.not (.existsMem 2 (DeltaZero.pairMemTest 3 8 6)))))
      (.not (.existsMem 2 (.and (DeltaZero.pairMemTest 3 8 6) (DeltaZero.pairMemTest 4 8 7))))))))

private theorem indexTest_iff {I : ZFSet} (j : ℕ ↪ I) (r : Fin 4) (z : ZFSet) :
    indexTest.Satisfies (· ∈ ·)
      ![ZFSet.prod I I,I,omega.value,columnIndexFunctionGraph j,
        columnIndexFunctionGraph (j ∘ write r),z] ↔ z ∈ indexGraph j r := by
  classical
  simp only [indexTest,DeltaZero.satisfies_existsMem,DeltaZero.Satisfies,
    DeltaZero.satisfies_orderedPairTest,DeltaZero.satisfies_pairMemTest,not_and_or,not_or,not_not]
  change (∃ x ∈ I, ∃ y ∈ I, z = ZFSet.pair x y ∧
    ((x = y ∧ ¬ ∃ n ∈ omega.value, ZFSet.pair n x ∈ columnIndexFunctionGraph j) ∨
     (∃ n ∈ omega.value, ZFSet.pair n x ∈ columnIndexFunctionGraph j ∧
       ZFSet.pair n y ∈ columnIndexFunctionGraph (j ∘ write r)))) ↔ _
  have hpre (x : ZFSet) : (∃ n ∈ omega.value,
      ZFSet.pair n x ∈ columnIndexFunctionGraph j) ↔ ∃ n, (j n).val = x := by
    constructor
    · rintro ⟨_,_,hn⟩
      obtain ⟨n,he⟩ := ZFSet.mem_range.mp hn
      exact ⟨n,(ZFSet.pair_inj.mp he).2⟩
    · rintro ⟨n,rfl⟩
      exact ⟨_,finiteOrdinal_mem_omega n,(pair_mem_columnIndexFunctionGraph _ _ _).mpr rfl⟩
  constructor
  · rintro ⟨x,hx,y,hy,rfl,he⟩
    apply (pair_mem_indexGraph j r ⟨x,hx⟩ ⟨y,hy⟩).mpr
    rcases he with ⟨rfl,hn⟩ | ⟨n,hn,hxj,hyj⟩
    · apply indexEquiv_off_fiber
      rintro ⟨m,hm⟩
      exact hn (hpre x |>.mpr ⟨m,congrArg Subtype.val hm⟩)
    · obtain ⟨m,hm⟩ := ZFSet.mem_range.mp hxj
      obtain ⟨hmn,hmx⟩ := ZFSet.pair_inj.mp hm
      have hy' : y = (j (write r m)).val := by
        rw [← hmn] at hyj
        exact (pair_mem_columnIndexFunctionGraph (j ∘ write r) m y).mp hyj
      have hx' : (⟨x,hx⟩ : I) = j m := Subtype.ext hmx.symm
      rw [hx',indexEquiv_fiber]
      exact Subtype.ext hy'.symm
  · intro hz
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hz
    refine ⟨i.val,i.property,(indexEquiv j r i).val,(indexEquiv j r i).property,rfl,?_⟩
    by_cases hi : i ∈ Set.range j
    · obtain ⟨n,rfl⟩ := hi
      right
      refine ⟨_,finiteOrdinal_mem_omega n,?_,?_⟩
      · exact (pair_mem_columnIndexFunctionGraph _ _ _).mpr rfl
      · rw [indexEquiv_fiber]
        exact (pair_mem_columnIndexFunctionGraph _ _ _).mpr rfl
    · left
      refine ⟨congrArg Subtype.val (indexEquiv_off_fiber j r i hi).symm,?_⟩
      rw [hpre]
      rintro ⟨n,hn⟩
      exact hi ⟨n,Subtype.ext hn⟩

/-- The full original index permutation graph is retained by actual ZF.
Only the whole original column graph is an input. -/
theorem indexGraph_mem_zf {M I : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M)
    (hI : I ∈ M) (j : ℕ ↪ I) (hj : columnIndexFunctionGraph j ∈ M) (r : Fin 4) :
    indexGraph j r ∈ M := by
  let code := TuringJump.Coding.PrimitiveCode.ofPrimrec (primrec_write r)
  have hK := columnIndexFunctionGraph_comp_mem_zf hM hZF hw hI j hj (write r) code
    (fun n => congrFun (TuringJump.Coding.PrimitiveCode.eval_ofPrimrec _ _) n)
  have hB := ZFSetClosure.prod_mem hM hZF hI hI
  let v : Fin 5 → membershipSetStructure M :=
    ![⟨⟨ZFSet.prod I I⟩,hB⟩,⟨⟨I⟩,hI⟩,⟨omega,hw⟩,
      ⟨⟨columnIndexFunctionGraph j⟩,hj⟩,⟨⟨columnIndexFunctionGraph (j ∘ write r)⟩,hK⟩]
  have hs := ZFSetClosure.deltaZero_sep_mem hM hZF indexTest v
  have he : ZFSet.sep (fun z => indexTest.Satisfies
      (fun x y : SetUniverse => x.value ∈ y.value)
      (Fin.snoc (fun k => (v k).val) ⟨z⟩)) (ZFSet.prod I I) = indexGraph j r := by
    ext z
    rw [ZFSet.mem_sep,DeltaZero.satisfies_setUniverse]
    have hv : (fun k => (Fin.snoc (α := fun _ => SetUniverse)
        (fun k => (v k).val) (⟨z⟩ : SetUniverse) k).value) =
        ![ZFSet.prod I I,I,omega.value,columnIndexFunctionGraph j,
          columnIndexFunctionGraph (j ∘ write r),z] := by
      funext k; fin_cases k <;> rfl
    rw [hv,indexTest_iff]
    exact and_iff_right_of_imp (by
      intro hz
      obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hz
      exact ZFSet.pair_mem_prod.mpr ⟨i.property,(indexEquiv j r i).property⟩)
  exact he ▸ hs

private theorem pair_mem_code_index {I : ZFSet} (e : I ≃ I) (p : Condition I)
    (i : I) (b : ZFSet) :
    ZFSet.pair (e i).val b ∈ code (conditionEquiv e p) ↔ ZFSet.pair i.val b ∈ code p := by
  rw [pair_mem_code,pair_mem_code]
  constructor
  · rintro ⟨k,c,hk,hc,hp⟩
    have hki : k = e i := Subtype.ext hk
    subst k
    exact ⟨i,c,rfl,hc,(mem_conditionEquiv e p i c).mp hp⟩
  · rintro ⟨k,c,hk,hc,hp⟩
    have hki : k = i := Subtype.ext hk
    subst k
    exact ⟨e i,c,rfl,hc,(mem_conditionEquiv e p i c).mpr hp⟩




/-- Parameters bound,P,I,omega,indexGraph,entry; bound variables p,q,i,k,b. -/
private def conditionTest : DeltaZero 6 :=
  .existsMem 1 (.existsMem 1 (.and (.orderedPairTest 5 6 7)
    (.allMem 2 (.allMem 2 (.allMem 3
      (DeltaZero.impTest (DeltaZero.pairMemTest 4 8 9) (DeltaZero.equivalenceTest (DeltaZero.pairMemTest 6 8 10) (DeltaZero.pairMemTest 7 9 10))))))))

private theorem conditionTest_iff {I : ZFSet} (j : ℕ ↪ I) (r : Fin 4) (z : ZFSet) :
    conditionTest.Satisfies (· ∈ ·)
      ![ZFSet.prod (conditionSet I) (conditionSet I),conditionSet I,I,omega.value,indexGraph j r,z] ↔
      z ∈ projectionTable (codedEquiv j r).toOrderEmbedding := by
  simp only [conditionTest,DeltaZero.satisfies_existsMem,DeltaZero.Satisfies,
    DeltaZero.satisfies_orderedPairTest,DeltaZero.satisfies_impTest,DeltaZero.satisfies_equivalenceTest,DeltaZero.satisfies_pairMemTest]
  change (∃ p ∈ conditionSet I, ∃ q ∈ conditionSet I, z = ZFSet.pair p q ∧
    ∀ i ∈ I, ∀ k ∈ I, ∀ b ∈ omega.value, ZFSet.pair i k ∈ indexGraph j r →
      (ZFSet.pair i b ∈ p ↔ ZFSet.pair k b ∈ q)) ↔ _
  constructor
  · rintro ⟨p,hp,q,hq,rfl,h⟩
    obtain ⟨p,rfl⟩ := mem_conditionSet.mp hp
    obtain ⟨q,rfl⟩ := mem_conditionSet.mp hq
    apply (pair_mem_projectionTable _ (orderEquiv I p) (orderEquiv I q)).mpr
    change codedEquiv j r (orderEquiv I p) = orderEquiv I q
    rw [codedEquiv_code]
    apply congrArg (orderEquiv I)
    apply Condition.ext
    ext ⟨k,b⟩
    have hh := h (indexEquiv j r |>.symm k).val (indexEquiv j r |>.symm k).property
      k.val k.property (bitCode b) (finiteOrdinal_mem_omega b.toNat)
      ((pair_mem_indexGraph j r _ _).mpr (Equiv.apply_symm_apply _ _))
    rw [← pair_mem_code_index (indexEquiv j r) p ((indexEquiv j r).symm k) (bitCode b)] at hh
    simp only [Equiv.apply_symm_apply] at hh
    have he (p : Condition I) : ZFSet.pair k.val (bitCode b) ∈ code p ↔ p.Mem k b := by
      exact entryCode_mem_code (p := p) (x := (k,b))
    exact (he _).symm.trans (hh.trans (he _))
  · intro hz
    obtain ⟨_,p,hp⟩ := ZFSet.mem_sep.mp hz
    refine ⟨p.val,p.mem,(codedEquiv j r p).val,(codedEquiv j r p).mem,hp,?_⟩
    intro i hi k hk b hb hik
    have hik' := (pair_mem_indexGraph j r ⟨i,hi⟩ ⟨k,hk⟩).mp hik
    obtain ⟨p,rfl⟩ := (orderEquiv I).surjective p
    rw [codedEquiv_code]
    change ZFSet.pair i b ∈ code p ↔ ZFSet.pair k b ∈ code (conditionEquiv (indexEquiv j r) p)
    have hkval : k = (indexEquiv j r ⟨i,hi⟩).val := (congrArg Subtype.val hik').symm
    rw [hkval]
    exact (pair_mem_code_index (indexEquiv j r) p ⟨i,hi⟩ b).symm

/-- Retention of the entire literal forcing isomorphism table. -/
theorem projectionTable_mem_zf {M I : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M)
    (hI : I ∈ M) (hP : conditionSet I ∈ M) (j : ℕ ↪ I)
    (hj : columnIndexFunctionGraph j ∈ M) (r : Fin 4) :
    projectionTable (codedEquiv j r).toOrderEmbedding ∈ M := by
  have hE := indexGraph_mem_zf hM hZF hw hI j hj r
  have hB := ZFSetClosure.prod_mem hM hZF hP hP
  let v : Fin 5 → membershipSetStructure M :=
    ![⟨⟨ZFSet.prod (conditionSet I) (conditionSet I)⟩,hB⟩,⟨⟨conditionSet I⟩,hP⟩,
      ⟨⟨I⟩,hI⟩,⟨omega,hw⟩,⟨⟨indexGraph j r⟩,hE⟩]
  have hs := ZFSetClosure.deltaZero_sep_mem hM hZF conditionTest v
  have he : ZFSet.sep (fun z => conditionTest.Satisfies
      (fun x y : SetUniverse => x.value ∈ y.value)
      (Fin.snoc (fun k => (v k).val) ⟨z⟩))
      (ZFSet.prod (conditionSet I) (conditionSet I)) =
      projectionTable (codedEquiv j r).toOrderEmbedding := by
    ext z
    rw [ZFSet.mem_sep,DeltaZero.satisfies_setUniverse]
    have hv : (fun k => (Fin.snoc (α := fun _ => SetUniverse)
        (fun k => (v k).val) (⟨z⟩ : SetUniverse) k).value) =
        ![ZFSet.prod (conditionSet I) (conditionSet I),conditionSet I,I,omega.value,indexGraph j r,z] := by
      funext k; fin_cases k <;> rfl
    rw [hv,conditionTest_iff]
    exact and_iff_right_of_imp (fun hz => (ZFSet.mem_sep.mp hz).1)
  exact he ▸ hs

/-- Ordinary generic transport over the same original model. Both cofinality
premises, the exact trace, and equality of the full extensions are conclusions.
No source program condition is asserted to survive this relabeling. -/
theorem exists_model_generic_same_extension_zf {M I : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M)
    (hI : I ∈ M) (hP : conditionSet I ∈ M) (hO : orderTable I ∈ M)
    (j : ℕ ↪ I) (hj : columnIndexFunctionGraph j ∈ M) (r : Fin 4)
    (F : Order.PFilter (CodedCondition (conditionSet I)))
    (hg : ∀ E ∈ M, CodedDense (conditionSet I) E → ∃ p ∈ F, p.val ∈ E) :
    ∃ G : Order.PFilter (CodedCondition (conditionSet I)),
      (∀ E ∈ M, CodedDense (conditionSet I) E → ∃ p ∈ G, p.val ∈ E) ∧
      codedExtension M {p | p ∈ genericFilterSet _ F} =
        codedExtension M {p | p ∈ genericFilterSet _ G} ∧
      SourceCofinal (OrderIso.refl (CodedCondition (conditionSet I))).toOrderEmbedding F ∧
      SourceCofinal (codedEquiv j r).toOrderEmbedding G ∧
      (∀ p, codedEquiv j r p ∈ G ↔ p ∈ F) := by
  let i := (OrderIso.refl (CodedCondition (conditionSet I))).toOrderEmbedding
  let e := (codedEquiv j r).toOrderEmbedding
  have hi : projectionTable i ∈ M := TwoColumnSwapTransport.identity_projectionTable_mem_zf hM hZF hP
  have he : projectionTable e ∈ M := projectionTable_mem_zf hM hZF hw hI hP j hj r
  have hO' : forcingOrderTable (P := conditionSet I) ∈ M :=
    orderTable_eq_forcingOrderTable I ▸ hO
  obtain ⟨G,hF,hG,htrace,hgen⟩ := exists_model_generic_transport_zf hM hZF i e
    (fun p => ⟨p,le_rfl⟩)
    (fun p => ⟨(codedEquiv j r).symm p,le_of_eq ((codedEquiv j r).apply_symm_apply p)⟩)
    hP hP hP hO' hO' hi he F hg
  exact ⟨G,hgen,codedExtension_eq_of_dense_trace_zf i e hM hZF hw hP hP hP hi he
    hO' hO' F G hF hG htrace,hF,hG,htrace⟩

/-- The value at the fixed even half is exactly the selected original quarter. -/
theorem eval_even_of_trace {I : ZFSet} (j : ℕ ↪ I) (r : Fin 4)
    (F G : Order.PFilter (CodedCondition (conditionSet I)))
    (htrace : ∀ p, codedEquiv j r p ∈ G ↔ p ∈ F) :
    codedNameEval (CodedCondition.val '' (G : Set (CodedCondition (conditionSet I)))) (columnName (halfColumn j false)) =
      codedNameEval (CodedCondition.val '' (F : Set (CodedCondition (conditionSet I)))) (columnName (quarter j r)) := by
  rw [eval_columnName_codedPFilter,eval_columnName_codedPFilter]
  congr 1
  ext n
  constructor
  · rintro ⟨p,hp,hbit⟩
    let q := (conditionEquiv (indexEquiv j r)).symm p
    have he : conditionEquiv (indexEquiv j r) q = p := OrderIso.apply_symm_apply _ _
    refine ⟨q,?_,?_⟩
    · apply (htrace (orderEquiv I q)).mp
      simpa only [codedEquiv_code,he] using hp
    · apply (mem_conditionEquiv (indexEquiv j r) q (quarter j r n) true).mp
      rw [indexEquiv_quarter,he]
      exact hbit
  · rintro ⟨p,hp,hbit⟩
    refine ⟨conditionEquiv (indexEquiv j r) p,?_,?_⟩
    · simpa only [codedEquiv_code] using (htrace (orderEquiv I p)).mpr hp
    · have hh := (mem_conditionEquiv (indexEquiv j r) p (quarter j r n) true).mpr hbit
      simpa only [indexEquiv_quarter,halfColumn_apply,Bool.toNat_false,Nat.add_zero] using hh

/-- Every actual finite condition off the whole fiber is fixed literally. -/
theorem conditionEquiv_eq_of_off_fiber {I : ZFSet} (j : ℕ ↪ I) (r : Fin 4)
    (p : Condition I) (hp : ∀ i ∈ p.support, i ∉ Set.range j) :
    conditionEquiv (indexEquiv j r) p = p := by
  apply Condition.ext
  ext ⟨i,b⟩
  change (Condition.map (indexEquiv j r).toEmbedding p).Mem i b ↔ p.Mem i b
  rw [Condition.mem_map]
  constructor
  · rintro ⟨k,hk,hb⟩
    have he := indexEquiv_off_fiber j r k (hp k (Condition.mem_support.mpr ⟨b,hb⟩))
    have hki : k = i := he.symm.trans hk
    exact hki ▸ hb
  · intro hb
    exact ⟨i,indexEquiv_off_fiber j r i (hp i (Condition.mem_support.mpr ⟨b,hb⟩)),hb⟩


private theorem code_mem_codes {I : ZFSet} (F : Order.PFilter (CodedCondition (conditionSet I)))
    (p : Condition I) : code p ∈ CodedCondition.val '' (F : Set (CodedCondition (conditionSet I))) ↔ orderEquiv I p ∈ F := by
  constructor
  · rintro ⟨q,hq,he⟩
    have : q = orderEquiv I p := CodedCondition.ext he
    exact this ▸ hq
  · intro h; exact ⟨orderEquiv I p,h,rfl⟩

private theorem top_mem_codes {I : ZFSet} (F : Order.PFilter (CodedCondition (conditionSet I))) :
    code (⊤ : Condition I) ∈ CodedCondition.val '' (F : Set (CodedCondition (conditionSet I))) := by
  rw [code_mem_codes]
  obtain ⟨p,hp⟩ := F.nonempty
  apply Order.PFilter.mem_of_le (x := p) _ hp
  simpa only [OrderIso.apply_symm_apply] using
    (orderEquiv I).monotone (show (orderEquiv I).symm p ≤ ⊤ from le_top)

/-- All nice names supported away from the entire fiber keep their exact values.
No membership or closure assumption about the particular name is required. -/
theorem eval_nice_off_fiber_of_trace {I : ZFSet} (j : ℕ ↪ I) (r : Fin 4)
    (F G : Order.PFilter (CodedCondition (conditionSet I)))
    (htrace : ∀ p, codedEquiv j r p ∈ G ↔ p ∈ F)
    {ν : ZFSet} (hν : HasNiceShape (⊤ : Condition I) ν)
    (hoff : ∀ n, j n ∉ nameSupport (I := I) ν) :
    codedNameEval (CodedCondition.val '' (G : Set (CodedCondition (conditionSet I)))) ν =
      codedNameEval (CodedCondition.val '' (F : Set (CodedCondition (conditionSet I)))) ν := by
  have hlabel (ρ : ZFSet) (p : Condition I) (hp : ZFSet.pair ρ (code p) ∈ ν) :
      code p ∈ CodedCondition.val '' (G : Set (CodedCondition (conditionSet I))) ↔ code p ∈ CodedCondition.val '' (F : Set (CodedCondition (conditionSet I))) := by
    rw [code_mem_codes,code_mem_codes]
    have he := conditionEquiv_eq_of_off_fiber j r p (by
      intro i hi
      rintro ⟨n,rfl⟩
      exact hoff n (support_subset_nameSupport hp hi))
    simpa only [codedEquiv_code,he] using htrace (orderEquiv I p)
  ext x
  rw [mem_codedNameEval,mem_codedNameEval]
  constructor
  · rintro ⟨ρ,c,hc,hg,hx⟩
    obtain ⟨n,p,hp⟩ := hν _ hc
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp hp
    refine ⟨_,_,hc,(hlabel _ _ hc).mp hg,?_⟩
    rw [codedNameEval_codedCheck _ _ (top_mem_codes F)]
    rwa [codedNameEval_codedCheck _ _ (top_mem_codes G)] at hx
  · rintro ⟨ρ,c,hc,hf,hx⟩
    obtain ⟨n,p,hp⟩ := hν _ hc
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp hp
    refine ⟨_,_,hc,(hlabel _ _ hc).mpr hf,?_⟩
    rw [codedNameEval_codedCheck _ _ (top_mem_codes G)]
    rwa [codedNameEval_codedCheck _ _ (top_mem_codes F)] at hx

/-- Complete exact re-presentation package for the parent source construction. -/
theorem exists_quarter_reindexed_generic_zf {M I : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M)
    (hI : I ∈ M) (hP : conditionSet I ∈ M) (hO : orderTable I ∈ M)
    (j : ℕ ↪ I) (hj : columnIndexFunctionGraph j ∈ M) (r : Fin 4)
    (F : Order.PFilter (CodedCondition (conditionSet I)))
    (hg : ∀ E ∈ M, CodedDense (conditionSet I) E → ∃ p ∈ F, p.val ∈ E) :
    ∃ G : Order.PFilter (CodedCondition (conditionSet I)),
      (∀ E ∈ M, CodedDense (conditionSet I) E → ∃ p ∈ G, p.val ∈ E) ∧
      codedExtension M {p | p ∈ genericFilterSet _ F} =
        codedExtension M {p | p ∈ genericFilterSet _ G} ∧
      SourceCofinal (OrderIso.refl (CodedCondition (conditionSet I))).toOrderEmbedding F ∧
      SourceCofinal (codedEquiv j r).toOrderEmbedding G ∧
      (∀ p, codedEquiv j r p ∈ G ↔ p ∈ F) ∧
      codedNameEval (CodedCondition.val '' (G : Set (CodedCondition (conditionSet I))))
          (columnName (halfColumn j false)) =
        codedNameEval (CodedCondition.val '' (F : Set (CodedCondition (conditionSet I))))
          (columnName (quarter j r)) ∧
      (∀ ν, HasNiceShape (⊤ : Condition I) ν → (∀ n, j n ∉ nameSupport (I := I) ν) →
        codedNameEval (CodedCondition.val '' (G : Set (CodedCondition (conditionSet I)))) ν =
          codedNameEval (CodedCondition.val '' (F : Set (CodedCondition (conditionSet I)))) ν) := by
  obtain ⟨G,hgG,hN,hF,hG,htrace⟩ :=
    exists_model_generic_same_extension_zf hM hZF hw hI hP hO j hj r F hg
  exact ⟨G,hgG,hN,hF,hG,htrace,eval_even_of_trace j r F G htrace,
    fun _ hν hoff => eval_nice_off_fiber_of_trace j r F G htrace hν hoff⟩

end TuringJump.Models.IndexedCohen.FiberReindexing
