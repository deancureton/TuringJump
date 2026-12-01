module

public import TuringJump.Models.Elementary.ExpandedHull
public import TuringJump.Models.Collapse.Formula

/-! Expanded hulls which fix an entire original countable transitive set.
Only the members of that set, the set itself, and the supplied parameters are seeded. -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder

/-- Retaining every member, with its already established collapse identity,
fixes the original set itself. -/
theorem collapseElement_fixed_of_members
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (X : S)
    (hmem : ∀ z ∈ X.val.value, SetUniverse.mk z ∈ S)
    (hfix : ∀ Y : S, Y.val.value ∈ X.val.value → collapseElement e Y = Y.val.value) :
    collapseElement e X = X.val.value := by
  apply ZFSet.ext
  intro z
  rw [mem_collapseElement]
  constructor
  · rintro ⟨Y, hy, rfl⟩
    simpa only [hfix Y hy] using hy
  · intro hz
    exact ⟨⟨⟨z⟩, hmem z hz⟩, hz, hfix _ hz⟩

/-- Membership induction proves identity on every original member of a
transitive set whose entire membership domain is retained in the hull. -/
theorem collapseElement_fixed_of_transitive
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    {A : ZFSet} (hA : A.IsTransitive)
    (hS : ∀ x ∈ A, SetUniverse.mk x ∈ S)
    (X : S) (hX : X.val.value ∈ A) :
    collapseElement e X = X.val.value := by
  have h : ∀ x : ZFSet, x ∈ A → ∀ Y : S, Y.val.value = x →
      collapseElement e Y = x := by
    intro x
    induction x using ZFSet.inductionOn with
    | h x ih =>
      intro hx Y hY
      subst x
      apply collapseElement_fixed_of_members e Y
      · intro z hz
        exact hS z (hA _ hx hz)
      · intro Z hz
        exact ih Z.val.value hz (hA _ hx hz) Z rfl
  exact h _ hX X rfl

/-- The original transitive set itself is fixed as soon as it is retained. -/
theorem collapseElement_fixed_transitiveSet
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    {A : ZFSet} (hA : A.IsTransitive)
    (hS : ∀ x ∈ A, SetUniverse.mk x ∈ S) (hAS : SetUniverse.mk A ∈ S) :
    collapseElement e ⟨⟨A⟩, hAS⟩ = A :=
  collapseElement_fixed_of_members e _ hS (collapseElement_fixed_of_transitive e hA hS)

/-- Every retained fixed object belongs to the actual collapsed model. -/
theorem mem_transitiveModelSet_of_fixed
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (X : S) (hX : collapseElement e X = X.val.value) :
    X.val.value ∈ transitiveModelSet e :=
  (mem_collapseRange _ _).mpr ⟨e.symm X, hX⟩

/-- Construct the expanded hull, enumerate it, and collapse it. No model axiom
or nonemptiness is required of the old transitive set A. -/
theorem exists_countable_fixed_expandedMembershipHull
    (R : ℕ → ZFSet → ZFSet → ZFSet → Prop)
    (f : ℕ → ZFSet → ZFSet → ZFSet)
    (A : ZFSet) (hAc : {x : ZFSet | x ∈ A}.Countable) (hAt : A.IsTransitive)
    (p : Set ZFSet) (hp : p.Countable) :
    letI := membershipExpansionStructure R f
    ∃ T : expandedMembershipLanguage.ElementarySubstructure SetUniverse,
      ∃ e : ℕ ≃ expandedMembershipReduct T,
      seed p ⊆ expandedMembershipReduct T ∧
      (expandedMembershipReduct T : Set SetUniverse).Countable ∧
      {x : ZFSet | x ∈ transitiveModelSet e}.Countable ∧
      (transitiveModelSet e).IsTransitive ∧
      (transitiveModelStructure e ⊨ membershipTheory) ∧
      (∀ x ∈ A, SetUniverse.mk x ∈ expandedMembershipReduct T) ∧
      (∃ hAS : SetUniverse.mk A ∈ expandedMembershipReduct T,
        collapseElement e ⟨⟨A⟩, hAS⟩ = A) ∧
      (∀ X : expandedMembershipReduct T, X.val.value ∈ A →
        collapseElement e X = X.val.value) ∧
      A ∈ transitiveModelSet e ∧ A ⊆ transitiveModelSet e ∧
      ∀ n (x y : expandedMembershipReduct T),
        SetUniverse.mk (f n x.val.value y.val.value) ∈ expandedMembershipReduct T := by
  let := membershipExpansionStructure R f
  let q : Set ZFSet := {x | x ∈ A} ∪ {A} ∪ p
  have hq : q.Countable := (hAc.union (Set.countable_singleton A)).union hp
  obtain ⟨T, hs, _hc, hTc, hf⟩ := exists_countable_expandedMembershipHull R f q hq
  have hn : ∀ n, finiteOrdinal n ∈ expandedMembershipReduct T :=
    fun n => hs (finiteOrdinal_mem_seed q n)
  let e := enumeration (expandedMembershipReduct T) hTc hn
  have hmembers : ∀ x ∈ A, SetUniverse.mk x ∈ expandedMembershipReduct T :=
    fun x hx => hs (parameters_mem_seed (Or.inl (Or.inl hx)))
  have hAS : SetUniverse.mk A ∈ expandedMembershipReduct T :=
    hs (parameters_mem_seed (Or.inl (Or.inr rfl)))
  have hfix := collapseElement_fixed_of_transitive e hAt hmembers
  have hfixA := collapseElement_fixed_transitiveSet e hAt hmembers hAS
  refine ⟨T, e, ?_, hTc, transitiveModelSet_countable e,
    transitiveModelSet_transitive e, transitiveModelStructure_model e,
    hmembers, ⟨hAS, hfixA⟩, hfix,
    mem_transitiveModelSet_of_fixed e _ hfixA, ?_, hf⟩
  · intro x hx
    rcases hx with (⟨z, hz, rfl⟩ | hx) | hx
    · exact hs (parameters_mem_seed (Or.inr hz))
    · exact hs (Or.inl (Or.inr hx))
    · exact hs (Or.inr hx)
  · intro x hx
    exact mem_transitiveModelSet_of_fixed e ⟨⟨x⟩, hmembers x hx⟩ (hfix _ hx)

end TuringJump.Models
