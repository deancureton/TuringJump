module

public import TuringJump.Models.Collapse.Conditions

/-! The actual union graph of a filter on finite sequences. -/

@[expose] public section
namespace TuringJump.Models.CodedCollapse

noncomputable def genericSequence (A : ZFSet)
    (G : Order.PFilter (CodedCondition (collapseConditionSet A))) : ZFSet :=
  ZFSet.sUnion (genericFilterSet (collapseConditionSet A) G)

theorem mem_genericSequence (A : ZFSet)
    (G : Order.PFilter (CodedCondition (collapseConditionSet A))) (x : ZFSet) :
    x ∈ genericSequence A G ↔ ∃ p : CodedCondition (collapseConditionSet A),
      p ∈ G ∧ x ∈ p.val := by
  simp only [genericSequence,ZFSet.mem_sUnion,mem_genericFilterSet]
  constructor
  · rintro ⟨c,⟨p,hp,rfl⟩,hx⟩
    exact ⟨p,hp,hx⟩
  · rintro ⟨p,hp,hx⟩
    exact ⟨p.val,⟨p,hp,rfl⟩,hx⟩

theorem genericSequence_no_junk (A : ZFSet)
    (G : Order.PFilter (CodedCondition (collapseConditionSet A)))
    {x : ZFSet} (hx : x ∈ genericSequence A G) :
    ∃ n : ℕ, ∃ a : A, x = ZFSet.pair (finiteOrdinal n).value a.val := by
  obtain ⟨p,_,hp⟩ := (mem_genericSequence A G x).mp hx
  rw [← sequenceCode_word A p] at hp
  obtain ⟨i,hi⟩ := (mem_sequenceCode A _ x).mp hp
  exact ⟨i.val,(word A p)[i],hi.symm⟩

theorem genericSequence_unique (A : ZFSet)
    (G : Order.PFilter (CodedCondition (collapseConditionSet A)))
    (n : ℕ) (a b : ZFSet)
    (ha : ZFSet.pair (finiteOrdinal n).value a ∈ genericSequence A G)
    (hb : ZFSet.pair (finiteOrdinal n).value b ∈ genericSequence A G) : a = b := by
  obtain ⟨p,hp,hpa⟩ := (mem_genericSequence A G _).mp ha
  obtain ⟨q,hq,hqb⟩ := (mem_genericSequence A G _).mp hb
  obtain ⟨r,_,hrp,hrq⟩ := G.directed p hp q hq
  have hra := (le_iff_subset A r p).mp hrp hpa
  have hrb := (le_iff_subset A r q).mp hrq hqb
  rw [← sequenceCode_word A r] at hra hrb
  obtain ⟨hi,he⟩ := (pair_mem_sequenceCode A _ n a).mp hra
  obtain ⟨hj,hf⟩ := (pair_mem_sequenceCode A _ n b).mp hrb
  exact he.symm.trans hf

theorem genericSequence_total (A : ZFSet)
    (G : Order.PFilter (CodedCondition (collapseConditionSet A)))
    (hG : ∀ n, ∃ p : CodedCondition (collapseConditionSet A),
      p ∈ G ∧ p.val ∈ lengthRequirement A n) (n : ℕ) :
    ∃ a : A, ZFSet.pair (finiteOrdinal n).value a.val ∈ genericSequence A G := by
  obtain ⟨p,hp,hn⟩ := hG n
  have hi := (mem_lengthRequirement A n p).mp hn
  refine ⟨(word A p)[n],(mem_genericSequence A G _).mpr ⟨p,hp,?_⟩⟩
  rw [← sequenceCode_word A p]
  exact (pair_mem_sequenceCode A _ _ _).mpr ⟨hi,rfl⟩

theorem genericSequence_onto (A : ZFSet)
    (G : Order.PFilter (CodedCondition (collapseConditionSet A)))
    (hG : ∀ a : A, ∃ p : CodedCondition (collapseConditionSet A),
      p ∈ G ∧ p.val ∈ valueRequirement A a) (a : A) :
    ∃ n : ℕ, ZFSet.pair (finiteOrdinal n).value a.val ∈ genericSequence A G := by
  obtain ⟨p,hp,ha⟩ := hG a
  obtain ⟨n,hn⟩ := (mem_valueRequirement A a p).mp ha
  exact ⟨n,(mem_genericSequence A G _).mpr ⟨p,hp,hn⟩⟩

/-- Exact graph semantics on the actual omega and original set, including all
members of the graph and surjectivity. Meeting requirements is the only generic
hypothesis; no enumeration is supplied. -/
theorem genericSequence_enumerates (A : ZFSet)
    (G : Order.PFilter (CodedCondition (collapseConditionSet A)))
    (hlen : ∀ n, ∃ p : CodedCondition (collapseConditionSet A),
      p ∈ G ∧ p.val ∈ lengthRequirement A n)
    (hval : ∀ a : A, ∃ p : CodedCondition (collapseConditionSet A),
      p ∈ G ∧ p.val ∈ valueRequirement A a) :
    (∀ x ∈ genericSequence A G, ∃ k ∈ omega.value, ∃ a ∈ A,
      x = ZFSet.pair k a) ∧
    (∀ k ∈ omega.value, ∃! a : ZFSet, a ∈ A ∧
      ZFSet.pair k a ∈ genericSequence A G) ∧
    (∀ a ∈ A, ∃ k ∈ omega.value,
      ZFSet.pair k a ∈ genericSequence A G) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨n,a,rfl⟩ := genericSequence_no_junk A G hx
    exact ⟨(finiteOrdinal n).value,finiteOrdinal_mem_omega n,a.val,a.property,rfl⟩
  · intro k hk
    obtain ⟨n,hn⟩ := (mem_omega_iff ⟨k⟩).mp hk
    have he : (finiteOrdinal n).value = k := congrArg SetUniverse.value hn
    obtain ⟨a,ha⟩ := genericSequence_total A G hlen n
    refine ⟨a.val,⟨a.property,he ▸ ha⟩,?_⟩
    intro b hb
    apply genericSequence_unique A G n b a.val
    · simpa only [he] using hb.2
    · exact ha
  · intro a ha
    obtain ⟨n,hn⟩ := genericSequence_onto A G hval ⟨a,ha⟩
    exact ⟨(finiteOrdinal n).value,finiteOrdinal_mem_omega n,hn⟩


end TuringJump.Models.CodedCollapse
