module

public import TuringJump.Models.ZF.ProductIntersection
public import TuringJump.Models.SetForcing.ProductOrderTable
public import TuringJump.Models.Cohen.WordPairGenericTransport
public import TuringJump.Models.DenseSuborders.NameClosure

/-! Exact finite coordinate factorization around an injective column.
The complementary factor retains the original graph labels. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.IndexedCohen.Coding

/-- Coordinates outside the entire selected column. -/
def columnComplement {I : ZFSet} (j : ℕ ↪ I) : Set I :=
  (Set.range j)ᶜ


/-- Literal complement in the original index set. -/
noncomputable def columnComplementSet {I : ZFSet} (j : ℕ ↪ I) : ZFSet :=
  I.sep (fun i => ¬ ∃ n : ℕ, (j n).val = i)

@[simp] theorem val_mem_columnComplementSet {I : ZFSet} (j : ℕ ↪ I) (i : I) :
    i.val ∈ columnComplementSet j ↔ i ∈ columnComplement j := by
  simp only [columnComplementSet,ZFSet.mem_sep,columnComplement,Set.mem_compl_iff,
    Set.mem_range]
  constructor
  · exact fun h ⟨n,hn⟩ => h.2 ⟨n,congrArg Subtype.val hn⟩
  · intro h; exact ⟨i.property,fun ⟨n,hn⟩ => h ⟨n,Subtype.ext hn⟩⟩

/-- Bounded Separation constructs the complement in the same original ZF model. -/
theorem columnComplementSet_mem_zf {M I : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M)
    (hI : I ∈ M) (j : ℕ ↪ I) (hj : columnIndexFunctionGraph j ∈ M) :
    columnComplementSet j ∈ M := by
  let test : DeltaZero 4 := .not (.existsMem 1 (.pairMemTest 2 4 3))
  let v : Fin 3 → membershipSetStructure M :=
    ![⟨⟨I⟩,hI⟩,⟨omega,hw⟩,⟨⟨columnIndexFunctionGraph j⟩,hj⟩]
  have hs := ZFSetClosure.deltaZero_sep_mem hM hZF test v
  have he : ZFSet.sep (fun z => test.Satisfies
      (fun x y : SetUniverse => x.value ∈ y.value)
      (Fin.snoc (fun i => (v i).val) ⟨z⟩)) I = columnComplementSet j := by
    apply ZFSet.ext
    intro z
    simp only [ZFSet.mem_sep,columnComplementSet]
    apply and_congr_right
    intro _
    simp only [test,DeltaZero.satisfies_setUniverse,DeltaZero.Satisfies,
      DeltaZero.satisfies_existsMem,DeltaZero.satisfies_pairMemTest]
    change (¬ ∃ n : SetUniverse, n.value ∈ omega.value ∧ ZFSet.pair n.value z ∈ columnIndexFunctionGraph j) ↔ _
    apply not_congr
    constructor
    · rintro ⟨n,hn,hp⟩
      obtain ⟨k,hk⟩ := (mem_omega_iff n).mp hn
      have hk' := congrArg SetUniverse.value hk
      exact ⟨k,((pair_mem_columnIndexFunctionGraph j k z).mp (hk' ▸ hp)).symm⟩
    · rintro ⟨n,hn⟩
      exact ⟨finiteOrdinal n,finiteOrdinal_mem_omega n,
        (pair_mem_columnIndexFunctionGraph j n z).mpr hn.symm⟩
  exact he ▸ hs

private theorem code_subset_complement_product {I : ZFSet} (j : ℕ ↪ I) (p : Condition I) :
    code p ⊆ ZFSet.prod (columnComplementSet j) omega.value ↔
      (↑p.support : Set I) ⊆ columnComplement j := by
  constructor
  · intro h i hi
    obtain ⟨b,hb⟩ := Condition.mem_support.mp hi
    have he := h (entryCode_mem_code.mpr hb)
    exact (val_mem_columnComplementSet j i).mp (ZFSet.pair_mem_prod.mp he).1
  · intro h z hz
    obtain ⟨⟨i,b⟩,hb,rfl⟩ := mem_code.mp hz
    exact ZFSet.pair_mem_prod.mpr
      ⟨(val_mem_columnComplementSet j i).mpr (h (Condition.mem_support.mpr ⟨b,hb⟩)),
        finiteOrdinal_mem_omega b.toNat⟩

/-- Actual complementary finite forcing retained by Separation from the original
condition set; no arbitrary finite-condition-set closure is assumed. -/
theorem columnComplementConditionSet_mem_zf {M I : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M)
    (hI : I ∈ M) (hP : conditionSet I ∈ M) (j : ℕ ↪ I)
    (hj : columnIndexFunctionGraph j ∈ M) :
    restrictedConditionSet (columnComplement j) ∈ M := by
  have hJ := columnComplementSet_mem_zf hM hZF hw hI j hj
  have hB := ZFSetClosure.prod_mem hM hZF hJ hw
  let test : DeltaZero 3 := .allMem 2 (.mem 3 1)
  let v : Fin 2 → membershipSetStructure M :=
    ![⟨⟨conditionSet I⟩,hP⟩,⟨⟨ZFSet.prod (columnComplementSet j) omega.value⟩,hB⟩]
  have hs := ZFSetClosure.deltaZero_sep_mem hM hZF test v
  have he : ZFSet.sep (fun z => test.Satisfies
      (fun x y : SetUniverse => x.value ∈ y.value)
      (Fin.snoc (fun i => (v i).val) ⟨z⟩)) (conditionSet I) =
      restrictedConditionSet (columnComplement j) := by
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_sep]
    constructor
    · rintro ⟨hz,ht⟩
      obtain ⟨p,rfl⟩ := mem_conditionSet.mp hz
      apply code_mem_restrictedConditionSet.mpr
      apply (code_subset_complement_product j p).mp
      intro a ha
      exact ht ⟨a⟩ ha
    · intro hz
      obtain ⟨_,p,rfl,hp⟩ := ZFSet.mem_sep.mp hz
      refine ⟨mem_conditionSet.mpr ⟨p,rfl⟩,?_⟩
      change ∀ a : SetUniverse, a.value ∈ code p →
        a.value ∈ ZFSet.prod (columnComplementSet j) omega.value
      exact fun a ha => (code_subset_complement_product j p).mpr hp ha
  exact he ▸ hs


/-- Original labels for the right finite restriction. -/
noncomputable def complementConditionCode {I : ZFSet} (j : ℕ ↪ I) (p : Condition I) : ZFSet :=
  code (Condition.map (Function.Embedding.subtype (fun i => i ∈ columnComplement j))
    (p.restrict (columnComplement j)))

@[simp] theorem mem_complementConditionCode {I : ZFSet} (j : ℕ ↪ I)
    (p : Condition I) (z : ZFSet) :
    z ∈ complementConditionCode j p ↔
      z ∈ code p ∧ z ∈ ZFSet.prod (columnComplementSet j) omega.value := by
  constructor
  · intro hz
    obtain ⟨⟨i,b⟩,hb,rfl⟩ := mem_code.mp hz
    obtain ⟨k,hk,hb⟩ := Condition.mem_map.mp hb
    have hp := Condition.mem_restrict.mp hb
    have hi : i ∈ columnComplement j := hk ▸ k.property
    have hb' : p.Mem i b := hk ▸ hp
    exact ⟨entryCode_mem_code.mpr hb',ZFSet.pair_mem_prod.mpr
      ⟨(val_mem_columnComplementSet j i).mpr hi,finiteOrdinal_mem_omega b.toNat⟩⟩
  · rintro ⟨hz,hJ⟩
    obtain ⟨⟨i,b⟩,hb,rfl⟩ := mem_code.mp hz
    have hi := (val_mem_columnComplementSet j i).mp (ZFSet.pair_mem_prod.mp hJ).1
    apply entryCode_mem_code.mpr
    exact Condition.mem_map.mpr ⟨⟨i,hi⟩,rfl,Condition.mem_restrict.mpr hb⟩

/-- Literal graph of the full factor, with an ordered pair of output labels. -/
noncomputable def columnFactorGraph {I : ZFSet} (j : ℕ ↪ I) : ZFSet :=
  ZFSet.range (fun p : Condition I => ZFSet.pair (code p)
    (ZFSet.pair (natConditionCode (columnProjection j p)) (complementConditionCode j p)))


-- P,T,N,R,I,omega,j,B,zero,one; candidate; p,t,l,r; n,i.
private def columnFactorTest : DeltaZero 12 :=
  .existsMem 1 (.existsMem 2 (.existsMem 3 (.existsMem 4
    (.and (.orderedPairTest 11 12 13)
      (.and (.orderedPairTest 13 14 15)
        (.and (.allMem 6 (.existsMem 5
          (.and (.pairMemTest 7 16 17)
            (.and (DeltaZero.equivalenceTest (.pairMemTest 14 16 9) (.pairMemTest 12 17 9))
              (DeltaZero.equivalenceTest (.pairMemTest 14 16 10) (.pairMemTest 12 17 10))))))
          (.and (.allMem 15 (.mem 16 12))
            (.allMem 12 (.not (.and (.mem 16 8) (.not (.mem 16 15))))))))))))

private theorem satisfies_columnFactorTest (v : Fin 12 → ZFSet) :
    columnFactorTest.Satisfies (· ∈ ·) v ↔
      ∃ p ∈ v 1, ∃ t ∈ v 2, ∃ l ∈ v 3, ∃ r ∈ v 4,
        v 11 = ZFSet.pair p t ∧ t = ZFSet.pair l r ∧
        (∀ n ∈ v 6, ∃ i ∈ v 5, ZFSet.pair n i ∈ v 7 ∧
          (ZFSet.pair n (v 9) ∈ l ↔ ZFSet.pair i (v 9) ∈ p) ∧
          (ZFSet.pair n (v 10) ∈ l ↔ ZFSet.pair i (v 10) ∈ p)) ∧
        (∀ a ∈ r, a ∈ p) ∧ (∀ a ∈ p, a ∈ v 8 → a ∈ r) := by
  simp only [columnFactorTest,DeltaZero.satisfies_existsMem,
    DeltaZero.satisfies_orderedPairTest,DeltaZero.Satisfies,
    DeltaZero.satisfies_pairMemTest,DeltaZero.satisfies_equivalenceTest]
  change (∃ p ∈ v 1, ∃ t ∈ v 2, ∃ l ∈ v 3, ∃ r ∈ v 4,
    v 11 = ZFSet.pair p t ∧ t = ZFSet.pair l r ∧
    (∀ n ∈ v 6, ∃ i ∈ v 5, ZFSet.pair n i ∈ v 7 ∧
      (ZFSet.pair n (v 9) ∈ l ↔ ZFSet.pair i (v 9) ∈ p) ∧
      (ZFSet.pair n (v 10) ∈ l ↔ ZFSet.pair i (v 10) ∈ p)) ∧
    (∀ a ∈ r, a ∈ p) ∧ (∀ a ∈ p, ¬ (a ∈ v 8 ∧ a ∉ r))) ↔ _
  simp only [not_and,not_not]

open WordPairCohenGroundEmbedding in
private theorem columnFactorTest_iff {I : ZFSet.{0}} (j : ℕ ↪ I) (B z : ZFSet) :
    columnFactorTest.Satisfies (· ∈ ·)
      ![B,conditionSet I,ZFSet.prod natCohenConditionSet (restrictedConditionSet (columnComplement j)),
        natCohenConditionSet,restrictedConditionSet (columnComplement j),I,omega.value,
        columnIndexFunctionGraph j,ZFSet.prod (columnComplementSet j) omega.value,
        bitCode false,bitCode true,z] ↔ z ∈ columnFactorGraph j := by
  rw [satisfies_columnFactorTest,columnFactorGraph,ZFSet.mem_range]
  change (∃ p ∈ conditionSet I, ∃ t ∈ ZFSet.prod natCohenConditionSet
    (restrictedConditionSet (columnComplement j)), ∃ l ∈ natCohenConditionSet,
    ∃ r ∈ restrictedConditionSet (columnComplement j), z = ZFSet.pair p t ∧
    t = ZFSet.pair l r ∧
    (∀ n ∈ omega.value, ∃ i ∈ I, ZFSet.pair n i ∈ columnIndexFunctionGraph j ∧
      (ZFSet.pair n (bitCode false) ∈ l ↔ ZFSet.pair i (bitCode false) ∈ p) ∧
      (ZFSet.pair n (bitCode true) ∈ l ↔ ZFSet.pair i (bitCode true) ∈ p)) ∧
    (∀ a ∈ r, a ∈ p) ∧
    (∀ a ∈ p, a ∈ ZFSet.prod (columnComplementSet j) omega.value → a ∈ r)) ↔ _
  constructor
  · rintro ⟨c,hc,t,_,l,hl,r,hr,hz,ht,hbits,hrp,hpr⟩
    obtain ⟨p,rfl⟩ := mem_conditionSet.mp hc
    obtain ⟨q,hq⟩ := (mem_natCohenConditionSet l).mp hl
    have hqbits (n : ℕ) (b : Bool) : q.Mem n b ↔ p.Mem (j n) b := by
      obtain ⟨i,_,hi,h0,h1⟩ := hbits (finiteOrdinal n).value (finiteOrdinal_mem_omega n)
      have hi' := (pair_mem_columnIndexFunctionGraph j n i).mp hi
      have hb : (ZFSet.pair (finiteOrdinal n).value (bitCode b) ∈ l ↔
          ZFSet.pair i (bitCode b) ∈ code p) := by cases b <;> assumption
      rw [← hq,pair_mem_natConditionCode,hi'] at hb
      exact hb.trans (entryCode_mem_code (p := p) (x := (j n,b)))
    have hq' : q = columnProjection j p := by
      apply Condition.ext
      ext ⟨n,b⟩
      exact (hqbits n b).trans (mem_columnProjection j p n b).symm
    have hrB := (code_subset_complement_product j
      ((orderEquiv I).symm (includeRestricted (columnComplement j) ⟨r,hr⟩))).mpr
        (code_mem_restrictedConditionSet.mp
          (show code ((orderEquiv I).symm (includeRestricted (columnComplement j) ⟨r,hr⟩)) ∈
            restrictedConditionSet (columnComplement j) from by
              simpa only [show code ((orderEquiv I).symm (includeRestricted (columnComplement j) ⟨r,hr⟩)) = r from
                congrArg CodedCondition.val ((orderEquiv I).apply_symm_apply _)] using hr))
    have hrB' : r ⊆ ZFSet.prod (columnComplementSet j) omega.value := by
      simpa only [show code ((orderEquiv I).symm (includeRestricted (columnComplement j) ⟨r,hr⟩)) = r from
        congrArg CodedCondition.val ((orderEquiv I).apply_symm_apply _)] using hrB
    have hr' : r = complementConditionCode j p := by
      ext a
      rw [mem_complementConditionCode]
      exact ⟨fun ha => ⟨hrp a ha,hrB' ha⟩,fun ha => hpr a ha.1 ha.2⟩
    refine ⟨p,?_⟩
    rw [ht,← hq,hq',hr'] at hz
    exact hz.symm
  · rintro ⟨p,rfl⟩
    have hl : natConditionCode (columnProjection j p) ∈ natCohenConditionSet :=
      (mem_natCohenConditionSet _).mpr ⟨_,rfl⟩
    have hr : complementConditionCode j p ∈ restrictedConditionSet (columnComplement j) :=
      code_mem_restrictedConditionSet.mpr (support_map_subtype _ _)
    refine ⟨code p,mem_conditionSet.mpr ⟨p,rfl⟩,_,ZFSet.pair_mem_prod.mpr ⟨hl,hr⟩,
      _,hl,_,hr,rfl,rfl,?_,?_,?_⟩
    · intro n hn
      obtain ⟨k,hk⟩ := (mem_omega_iff (⟨n⟩ : SetUniverse)).mp hn
      have hk' := congrArg SetUniverse.value hk
      change (finiteOrdinal k).value = n at hk'
      rw [← hk']
      refine ⟨(j k).val,(j k).property,(pair_mem_columnIndexFunctionGraph j k _).mpr rfl,?_,?_⟩
      · rw [pair_mem_natConditionCode,mem_columnProjection]
        exact (entryCode_mem_code (p := p) (x := (j k,false))).symm
      · rw [pair_mem_natConditionCode,mem_columnProjection]
        exact (entryCode_mem_code (p := p) (x := (j k,true))).symm
    · intro a ha; exact ((mem_complementConditionCode j p a).mp ha).1
    · intro a ha hb; exact (mem_complementConditionCode j p a).mpr ⟨ha,hb⟩

open WordPairCohenGroundEmbedding in
/-- One actual bounded Separation retains the literal full factor graph in the
same original ground, with both bit values tested and all holes preserved. -/
theorem columnFactorGraph_mem_zf {M I : ZFSet.{0}} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M)
    (hI : I ∈ M) (hP : conditionSet I ∈ M) (j : ℕ ↪ I)
    (hj : columnIndexFunctionGraph j ∈ M) : columnFactorGraph j ∈ M := by
  have hN := natCohenConditionSet_mem_zf hM hZF hw
  have hR := columnComplementConditionSet_mem_zf hM hZF hw hI hP j hj
  have hJ := columnComplementSet_mem_zf hM hZF hw hI j hj
  let T := ZFSet.prod natCohenConditionSet (restrictedConditionSet (columnComplement j))
  have hT : T ∈ M := ZFSetClosure.prod_mem hM hZF hN hR
  let B := ZFSet.prod (conditionSet I) T
  have hB : B ∈ M := ZFSetClosure.prod_mem hM hZF hP hT
  have hJB := ZFSetClosure.prod_mem hM hZF hJ hw
  let v : Fin 11 → membershipSetStructure M :=
    ![⟨⟨B⟩,hB⟩,⟨⟨conditionSet I⟩,hP⟩,⟨⟨T⟩,hT⟩,⟨⟨natCohenConditionSet⟩,hN⟩,
      ⟨⟨restrictedConditionSet (columnComplement j)⟩,hR⟩,⟨⟨I⟩,hI⟩,⟨omega,hw⟩,
      ⟨⟨columnIndexFunctionGraph j⟩,hj⟩,⟨⟨ZFSet.prod (columnComplementSet j) omega.value⟩,hJB⟩,
      ⟨finiteOrdinal 0,hM _ hw (finiteOrdinal_mem_omega 0)⟩,
      ⟨finiteOrdinal 1,hM _ hw (finiteOrdinal_mem_omega 1)⟩]
  have hs := ZFSetClosure.deltaZero_sep_mem hM hZF columnFactorTest v
  have he : ZFSet.sep (fun z => columnFactorTest.Satisfies
      (fun x y : SetUniverse => x.value ∈ y.value)
      (Fin.snoc (fun i => (v i).val) ⟨z⟩)) B = columnFactorGraph j := by
    ext z
    rw [ZFSet.mem_sep,DeltaZero.satisfies_setUniverse]
    have hv : (fun i => (Fin.snoc (α := fun _ => SetUniverse) (fun i => (v i).val) (⟨z⟩ : SetUniverse) i).value) =
        ![B,conditionSet I,T,natCohenConditionSet,restrictedConditionSet (columnComplement j),
          I,omega.value,columnIndexFunctionGraph j,ZFSet.prod (columnComplementSet j) omega.value,
          bitCode false,bitCode true,z] := by
      funext i; fin_cases i <;> rfl
    rw [hv,columnFactorTest_iff]
    apply and_iff_right_of_imp
    intro hz
    obtain ⟨p,rfl⟩ := ZFSet.mem_range.mp hz
    apply ZFSet.pair_mem_prod.mpr
    refine ⟨mem_conditionSet.mpr ⟨p,rfl⟩,ZFSet.pair_mem_prod.mpr ⟨?_,?_⟩⟩
    · exact (mem_natCohenConditionSet _).mpr ⟨_,rfl⟩
    · exact code_mem_restrictedConditionSet.mpr (support_map_subtype _ _)
  exact he ▸ hs

/-- Original-ZF product order retention, used for the full factor target. -/
theorem productForcingOrderTable_mem_zf {M P Q : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    [Preorder (CodedCondition P)] [Preorder (CodedCondition Q)]
    (hP : P ∈ M) (hQ : Q ∈ M)
    (hOP : SetForcing.forcingOrderTable (P := P) ∈ M)
    (hOQ : SetForcing.forcingOrderTable (P := Q) ∈ M) :
    SetForcing.forcingOrderTable (P := ZFSet.prod P Q) ∈ M := by
  exact SetForcing.product_forcingOrderTable_mem_zf hM hZF hP hQ hOP hOQ



end TuringJump.Models.IndexedCohen.Coding
