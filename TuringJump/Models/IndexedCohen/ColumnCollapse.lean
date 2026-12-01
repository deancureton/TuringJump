module

public import TuringJump.Models.IndexedCohen.MovingConditions
public import TuringJump.Models.ZF.IndexedCohenColumnClosure

/-! Literal collapse of an entire retained column index table. The original
index set need not be countable, and the collapsed index set need not be
externally uncountable. Every selected index is retained individually. -/

@[expose] public section
namespace TuringJump.Models.IndexedCohen.Coding
open FirstOrder

variable {S : membershipLanguage.ElementarySubstructure SetUniverse}
  (e : ℕ ≃ S) (I : S) (j : ℕ ↪ I.val.value)
  (hj : ∀ n, SetUniverse.mk (j n).val ∈ S)

/-- The selected original injection transported on precisely its retained
values. Injectivity follows from the actual collapse, not native cardinality. -/
noncomputable def collapsedColumnEmbedding : ℕ ↪ collapseElement e I where
  toFun n := ⟨collapseElement e ⟨⟨(j n).val⟩,hj n⟩,
    (collapseElement_mem_iff e _ I).mpr (j n).property⟩
  inj' := by
    intro m n h
    have h' := collapseElement_injective e (congrArg Subtype.val h)
    exact j.injective (Subtype.ext (congrArg (fun x : S => x.val.value) h'))

/-- The whole infinite column table, with its genuine natural-number inputs,
collapses to exactly the native column table. No extra entries appear. -/
theorem collapseElement_columnIndexFunctionGraph
    (hn : ∀ n, finiteOrdinal n ∈ S) (J : S)
    (hJ : J.val.value = columnIndexFunctionGraph j) :
    collapseElement e J = columnIndexFunctionGraph (collapsedColumnEmbedding e I j hj) := by
  apply ZFSet.ext
  intro z
  rw [columnIndexFunctionGraph, ZFSet.mem_range]
  constructor
  · intro hz
    obtain ⟨q,hq,rfl⟩ := (mem_collapseElement e J z).mp hz
    rw [hJ,columnIndexFunctionGraph,ZFSet.mem_range] at hq
    obtain ⟨n,hnq⟩ := hq
    refine ⟨n,?_⟩
    have hp := collapseElement_pair e ⟨finiteOrdinal n,hn n⟩
      ⟨⟨(j n).val⟩,hj n⟩ q hnq.symm
    rw [collapseElement_numeral e hn n] at hp
    exact hp.symm
  · rintro ⟨n,rfl⟩
    let a : S := ⟨finiteOrdinal n,hn n⟩
    let b : S := ⟨⟨(j n).val⟩,hj n⟩
    let q : S := ⟨⟨ZFSet.pair a.val.value b.val.value⟩,elementary_pair_mem S a b⟩
    apply (mem_collapseElement e J _).mpr
    refine ⟨q,?_,?_⟩
    · rw [hJ,columnIndexFunctionGraph,ZFSet.mem_range]
      exact ⟨n,rfl⟩
    · have hp := collapseElement_pair e a b q rfl
      rw [show collapseElement e a = (finiteOrdinal n).value from
        collapseElement_numeral e hn n] at hp
      exact hp

/-- Every bit on the selected column is reflected exactly, for any retained
condition graph (indeed any retained set). This supplies the support argument
without retaining a set containing the entire original support. -/
theorem pair_collapsedColumnEmbedding_mem_iff
    (hn : ∀ n, finiteOrdinal n ∈ S) (q : S) (n : ℕ) (b : Bool) :
    ZFSet.pair (collapsedColumnEmbedding e I j hj n).val (bitCode b) ∈ collapseElement e q ↔
      ZFSet.pair (j n).val (bitCode b) ∈ q.val.value := by
  have h := pair_mem_collapseElement_iff e ⟨⟨(j n).val⟩,hj n⟩
    ⟨⟨bitCode b⟩,hn b.toNat⟩ q
  rw [collapseElement_bitCode e hn b] at h
  exact h

/-- A native active name label using a selected coordinate lifts to an actual
source active label using that same original coordinate. No retention of the
whole source support set, or collapse of a nice-name operator, is needed. -/
theorem collapsedColumnEmbedding_mem_nameSupport
    (hn : ∀ n, finiteOrdinal n ∈ S) (P nu : S)
    (hP : P.val.value = conditionSet I.val.value) (n : ℕ)
    (h : collapsedColumnEmbedding e I j hj n ∈ nameSupport (collapseElement e nu)) :
    j n ∈ nameSupport nu.val.value := by
  obtain ⟨r,⟨rho,hr⟩,hi⟩ := h
  obtain ⟨sigma,q,hs,hq,hm⟩ := pair_mem_collapseElement_lift e nu hr
  have hqP : q.val.value ∈ P.val.value := by
    apply (collapseElement_mem_iff e q P).mp
    rw [hq,collapseElement_indexedCohenConditionSet e hn I P hP]
    exact ZFSet.mem_range.mpr ⟨r,rfl⟩
  rw [hP,conditionSet,ZFSet.mem_range] at hqP
  obtain ⟨s,hsq⟩ := hqP
  refine ⟨s,⟨sigma.val.value,?_⟩,?_⟩
  · simpa only [hsq] using hm
  · obtain ⟨b,hb⟩ := Condition.mem_support.mp hi
    apply Condition.mem_support.mpr
    refine ⟨b,?_⟩
    apply entryCode_mem_code.mp
    change ZFSet.pair (j n).val (bitCode b) ∈ code s
    rw [hsq]
    apply (pair_collapsedColumnEmbedding_mem_iff e I j hj hn q n b).mp
    rw [hq]
    exact (entryCode_mem_code (p := r) (x := (collapsedColumnEmbedding e I j hj n,b))).mpr hb

/-- The native column name is constructed inside the actual collapsed ZF
ground from the retained original index table. There is no assumed membership
of the desired name or equality with an externally chosen native nice name. -/
theorem collapsedColumnName_mem_zf
    (hn : ∀ n, finiteOrdinal n ∈ S) (hw : omega ∈ S) (J : S)
    (hJ : J.val.value = columnIndexFunctionGraph j)
    (hZF : membershipSetStructure (transitiveModelSet e) ⊨ membershipZFTheory)
    (hP : conditionSet (collapseElement e I) ∈ transitiveModelSet e) :
    columnName (collapsedColumnEmbedding e I j hj) ∈ transitiveModelSet e := by
  have hI : collapseElement e I ∈ transitiveModelSet e :=
    (mem_collapseRange _ _).mpr ⟨e.symm I,rfl⟩
  have hW : omega.value ∈ transitiveModelSet e := by
    rw [← collapseElement_omega e hn hw]
    exact (mem_collapseRange _ _).mpr ⟨e.symm ⟨omega,hw⟩,rfl⟩
  have hG : columnIndexFunctionGraph (collapsedColumnEmbedding e I j hj) ∈ transitiveModelSet e := by
    rw [← collapseElement_columnIndexFunctionGraph e I j hj hn J hJ]
    exact (mem_collapseRange _ _).mpr ⟨e.symm J,rfl⟩
  exact columnName_mem_zf (transitiveModelSet_transitive e) hZF hW hI hP _ hG

end TuringJump.Models.IndexedCohen.Coding
