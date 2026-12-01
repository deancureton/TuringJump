module

public import TuringJump.Models.SetForcing.CountableGeneric

/-! Finite sequence graphs for collapsing an original set. -/

@[expose] public section
namespace TuringJump.Models.CodedCollapse
open scoped Classical

noncomputable def sequenceCode (A : ZFSet) (w : List A) : ZFSet :=
  ZFSet.range (fun i : Fin w.length =>
    ZFSet.pair (finiteOrdinal i.val).value (w[i]).val)

theorem mem_sequenceCode (A : ZFSet) (w : List A) (x : ZFSet) :
    x ∈ sequenceCode A w ↔ ∃ i : Fin w.length,
      ZFSet.pair (finiteOrdinal i.val).value (w[i]).val = x :=
  ZFSet.mem_range

theorem pair_mem_sequenceCode (A : ZFSet) (w : List A) (n : ℕ) (a : ZFSet) :
    ZFSet.pair (finiteOrdinal n).value a ∈ sequenceCode A w ↔
      ∃ h : n < w.length, (w[n]).val = a := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := (mem_sequenceCode A w _).mp h
    obtain ⟨hn,ha⟩ := ZFSet.pair_inj.mp hi
    have he : i.val = n := finiteOrdinal_injective (SetUniverse.ext hn)
    subst n
    exact ⟨i.isLt,ha⟩
  · rintro ⟨h,rfl⟩
    exact (mem_sequenceCode A w _).mpr ⟨⟨n,h⟩,rfl⟩

theorem sequenceCode_injective (A : ZFSet) : Function.Injective (sequenceCode A) := by
  intro u v he
  have hlen : u.length = v.length := by
    apply Nat.le_antisymm
    · by_contra h
      have hlt : v.length < u.length := Nat.lt_of_not_ge h
      have hm := (pair_mem_sequenceCode A u v.length (u[v.length]).val).mpr ⟨hlt,rfl⟩
      rw [he] at hm
      obtain ⟨hh,_⟩ := (pair_mem_sequenceCode A v _ _).mp hm
      exact (Nat.lt_irrefl _ hh)
    · by_contra h
      have hlt : u.length < v.length := Nat.lt_of_not_ge h
      have hm := (pair_mem_sequenceCode A v u.length (v[u.length]).val).mpr ⟨hlt,rfl⟩
      rw [← he] at hm
      obtain ⟨hh,_⟩ := (pair_mem_sequenceCode A u _ _).mp hm
      exact (Nat.lt_irrefl _ hh)
  apply List.ext_getElem hlen
  intro i hi hj
  apply Subtype.ext
  have hm := (pair_mem_sequenceCode A u i (u[i]).val).mpr ⟨hi,rfl⟩
  rw [he] at hm
  exact ((pair_mem_sequenceCode A v _ _).mp hm).choose_spec.symm

noncomputable def collapseConditionSet (A : ZFSet) : ZFSet :=
  ZFSet.range (sequenceCode A)

noncomputable def wordEquiv (A : ZFSet) : List A ≃ CodedCondition (collapseConditionSet A) :=
  Equiv.ofBijective (fun w => ⟨sequenceCode A w,ZFSet.mem_range.mpr ⟨w,rfl⟩⟩)
    ⟨fun _ _ h => sequenceCode_injective A (congrArg CodedCondition.val h),by
      intro p
      obtain ⟨w,hw⟩ := ZFSet.mem_range.mp p.mem
      exact ⟨w,CodedCondition.ext hw⟩⟩

noncomputable def word (A : ZFSet) (p : CodedCondition (collapseConditionSet A)) : List A :=
  (wordEquiv A).symm p

@[simp] theorem word_wordEquiv (A : ZFSet) (w : List A) :
    word A (wordEquiv A w) = w := (wordEquiv A).symm_apply_apply w

@[simp] theorem val_wordEquiv (A : ZFSet) (w : List A) :
    (wordEquiv A w).val = sequenceCode A w := rfl

noncomputable instance forcingPreorder (A : ZFSet) :
    Preorder (CodedCondition (collapseConditionSet A)) where
  le q p := word A p <+: word A q
  le_refl _ := List.prefix_rfl
  le_trans _ _ _ h₁ h₂ := h₂.trans h₁

theorem sequenceCode_word (A : ZFSet) (p : CodedCondition (collapseConditionSet A)) :
    sequenceCode A (word A p) = p.val :=
  congrArg CodedCondition.val ((wordEquiv A).apply_symm_apply p)

theorem sequenceCode_subset_of_prefix (A : ZFSet) {u v : List A} (h : u <+: v) :
    sequenceCode A u ⊆ sequenceCode A v := by
  intro x hx
  obtain ⟨i,rfl⟩ := (mem_sequenceCode A u x).mp hx
  apply (pair_mem_sequenceCode A v _ _).mpr
  exact ⟨Nat.lt_of_lt_of_le i.isLt h.length_le,congrArg Subtype.val (h.getElem i.isLt).symm⟩

theorem prefix_of_sequenceCode_subset (A : ZFSet) {u v : List A}
    (h : sequenceCode A u ⊆ sequenceCode A v) : u <+: v := by
  have hl : u.length ≤ v.length := by
    by_contra hn
    have hi : v.length < u.length := Nat.lt_of_not_ge hn
    obtain ⟨hh,_⟩ := (pair_mem_sequenceCode A v v.length (u[v.length]).val).mp
      (h ((pair_mem_sequenceCode A u _ _).mpr ⟨hi,rfl⟩))
    exact Nat.lt_irrefl _ hh
  apply List.prefix_iff_getElem.mpr
  refine ⟨hl,?_⟩
  intro i hi
  apply Subtype.ext
  exact ((pair_mem_sequenceCode A v i (u[i]).val).mp
    (h ((pair_mem_sequenceCode A u _ _).mpr ⟨hi,rfl⟩))).choose_spec.symm

theorem le_iff_subset (A : ZFSet) (p q : CodedCondition (collapseConditionSet A)) :
    p ≤ q ↔ q.val ⊆ p.val := by
  change word A q <+: word A p ↔ _
  rw [← sequenceCode_word A q,← sequenceCode_word A p]
  exact ⟨sequenceCode_subset_of_prefix A,prefix_of_sequenceCode_subset A⟩

noncomputable def valueRequirement (A : ZFSet) (a : A) : ZFSet :=
  ZFSet.sep (fun c => ∃ n : ℕ, ZFSet.pair (finiteOrdinal n).value a.val ∈ c)
    (collapseConditionSet A)

noncomputable def lengthRequirement (A : ZFSet) (n : ℕ) : ZFSet :=
  ZFSet.sep (fun c => ∃ a : ZFSet, ZFSet.pair (finiteOrdinal n).value a ∈ c)
    (collapseConditionSet A)

@[simp] theorem mem_valueRequirement (A : ZFSet) (a : A)
    (p : CodedCondition (collapseConditionSet A)) :
    p.val ∈ valueRequirement A a ↔ ∃ n : ℕ,
      ZFSet.pair (finiteOrdinal n).value a.val ∈ p.val := by
  simp only [valueRequirement,ZFSet.mem_sep,and_iff_right p.mem]

@[simp] theorem mem_lengthRequirement (A : ZFSet) (n : ℕ)
    (p : CodedCondition (collapseConditionSet A)) :
    p.val ∈ lengthRequirement A n ↔ n < (word A p).length := by
  rw [lengthRequirement,ZFSet.mem_sep,and_iff_right p.mem,← sequenceCode_word A p]
  constructor
  · rintro ⟨a,ha⟩
    exact ((pair_mem_sequenceCode A _ _ _).mp ha).choose
  · intro h
    exact ⟨((word A p)[n]).val,(pair_mem_sequenceCode A _ _ _).mpr ⟨h,rfl⟩⟩

theorem valueRequirement_dense (A : ZFSet) (a : A) :
    CodedDense (collapseConditionSet A) (valueRequirement A a) := by
  intro p
  refine ⟨wordEquiv A (word A p ++ [a]),?_,?_⟩
  · change word A p <+: word A (wordEquiv A _)
    rw [word_wordEquiv]
    exact List.prefix_append _ _
  · rw [mem_valueRequirement,val_wordEquiv]
    refine ⟨(word A p).length,(pair_mem_sequenceCode A _ _ _).mpr ⟨by simp,?_⟩⟩
    simp

theorem lengthRequirement_dense (A : ZFSet) (hA : A.Nonempty) (n : ℕ) :
    CodedDense (collapseConditionSet A) (lengthRequirement A n) := by
  obtain ⟨a,ha⟩ := hA
  intro p
  let w := word A p ++ List.replicate (n+1) (⟨a,ha⟩ : A)
  refine ⟨wordEquiv A w,?_,(mem_lengthRequirement A n _).mpr ?_⟩
  · change word A p <+: word A (wordEquiv A w)
    rw [word_wordEquiv]
    exact List.prefix_append _ _
  · rw [word_wordEquiv]
    simp only [w,List.length_append,List.length_replicate]
    omega

end TuringJump.Models.CodedCollapse
