module

public import TuringJump.Models.IndexedCohen.NiceShapeCollapse

/-! Literal collapse of the actual source column-name syntax. Native finite
labels are lifted as actual finite source conditions; no arbitrary inverse
name is substituted for the column construction. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.IndexedCohen.Coding
open FirstOrder FirstOrder.Language

private theorem topCode_eq_zero (I : ZFSet) :
    code (⊤ : Condition I) = (finiteOrdinal 0).value := by
  rw [finiteOrdinal_zero_value]
  ext z
  simp only [mem_code,Condition.graph_top,Finset.notMem_empty,false_and,exists_false,ZFSet.notMem_empty]

private theorem collapseElement_checkedNumeral
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (hn : ∀ n, finiteOrdinal n ∈ S)
    (hcheck : ∀ t x : S, SetUniverse.mk (codedCheck t.val.value x.val.value) ∈ S)
    (huncheck : ∀ t x : S, SetUniverse.mk (codedUncheck t.val.value x.val.value) ∈ S)
    (I : S) (C : S) (n : ℕ)
    (hC : C.val.value = codedCheck (code (⊤ : Condition I.val.value)) (finiteOrdinal n).value) :
    collapseElement e C =
      codedCheck (code (⊤ : Condition (collapseElement e I))) (finiteOrdinal n).value := by
  let Top : S := ⟨finiteOrdinal 0,hn 0⟩
  let N : S := ⟨finiteOrdinal n,hn n⟩
  have h := collapseElement_check e hcheck huncheck Top N
  have he : (⟨⟨codedCheck Top.val.value N.val.value⟩,hcheck Top N⟩ : S) = C := by
    apply Subtype.ext
    apply SetUniverse.ext
    rw [hC,topCode_eq_zero]
  rw [he] at h
  change collapseElement e C = codedCheck
    (collapseElement e ⟨finiteOrdinal 0,hn 0⟩) (collapseElement e ⟨finiteOrdinal n,hn n⟩) at h
  simpa only [collapseElement_numeral e hn,topCode_eq_zero] using h

/-- The entire actual source column name collapses to the actual native column
name, with its original empty-condition checked-numeral anchor preserved. No
native membership-only conclusion or nice-name selector identity is substituted. -/
theorem collapseElement_columnName
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (hn : ∀ n, finiteOrdinal n ∈ S)
    (hcheck : ∀ t x : S, SetUniverse.mk (codedCheck t.val.value x.val.value) ∈ S)
    (huncheck : ∀ t x : S, SetUniverse.mk (codedUncheck t.val.value x.val.value) ∈ S)
    (I : S) (j : ℕ ↪ I.val.value) (hj : ∀ n, SetUniverse.mk (j n).val ∈ S)
    (Col : S) (hCol : Col.val.value = columnName j) :
    collapseElement e Col = columnName (collapsedColumnEmbedding e I j hj) := by
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨q,hq,rfl⟩ := (mem_collapseElement e Col z).mp hz
    rw [hCol] at hq
    obtain ⟨n,p,hp,hpair⟩ := mem_columnName.mp hq
    have hparts := elementary_pair_components_mem S
      (codedCheck (code (⊤ : Condition I.val.value)) (finiteOrdinal n).value) (code p)
      (show SetUniverse.mk (ZFSet.pair
        (codedCheck (code (⊤ : Condition I.val.value)) (finiteOrdinal n).value) (code p)) ∈ S by
        rw [hpair]
        exact q.property)
    let C : S := ⟨⟨codedCheck (code (⊤ : Condition I.val.value)) (finiteOrdinal n).value⟩,hparts.1⟩
    let D : S := ⟨⟨code p⟩,hparts.2⟩
    obtain ⟨r,hr⟩ := collapse_code_is_condition e hn I D p rfl
    have hNativeBit : r.Mem (collapsedColumnEmbedding e I j hj n) true := by
      apply (entryCode_mem_code (p := r) (x := (collapsedColumnEmbedding e I j hj n,true))).mp
      change ZFSet.pair (collapsedColumnEmbedding e I j hj n).val (bitCode true) ∈ code r
      rw [hr]
      exact (pair_collapsedColumnEmbedding_mem_iff e I j hj hn D n true).mpr
        ((entryCode_mem_code (p := p) (x := (j n,true))).mpr hp)
    apply mem_columnName.mpr
    refine ⟨n,r,hNativeBit,?_⟩
    have he := collapseElement_pair e C D q hpair.symm
    rw [collapseElement_checkedNumeral e hn hcheck huncheck I C n rfl,← hr] at he
    exact he.symm
  · intro hz
    obtain ⟨n,r,hr,rfl⟩ := mem_columnName.mp hz
    obtain ⟨p,D,hD,hDnative⟩ := exists_retained_code e hn I r
    have hSourceBit : p.Mem (j n) true := by
      apply (entryCode_mem_code (p := p) (x := (j n,true))).mp
      rw [← hD]
      apply (pair_collapsedColumnEmbedding_mem_iff e I j hj hn D n true).mp
      rw [hDnative]
      exact (entryCode_mem_code (p := r) (x := (collapsedColumnEmbedding e I j hj n,true))).mpr hr
    let Top : S := ⟨finiteOrdinal 0,hn 0⟩
    let N : S := ⟨finiteOrdinal n,hn n⟩
    let C : S := ⟨⟨codedCheck Top.val.value N.val.value⟩,hcheck Top N⟩
    let q : S := ⟨⟨ZFSet.pair C.val.value D.val.value⟩,elementary_pair_mem S C D⟩
    have hC : C.val.value =
        codedCheck (code (⊤ : Condition I.val.value)) (finiteOrdinal n).value := by
      rw [topCode_eq_zero]
    apply (mem_collapseElement e Col _).mpr
    refine ⟨q,?_,?_⟩
    · rw [hCol]
      apply mem_columnName.mpr
      refine ⟨n,p,hSourceBit,?_⟩
      change ZFSet.pair _ (code p) = ZFSet.pair C.val.value D.val.value
      rw [hC,hD]
    · have he := collapseElement_pair e C D q rfl
      rw [collapseElement_checkedNumeral e hn hcheck huncheck I C n hC,hDnative] at he
      exact he


end TuringJump.Models.IndexedCohen.Coding
