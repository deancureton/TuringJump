module

public import TuringJump.Models.Cohen.AdaptiveGroundTables
public import TuringJump.Cohen.Insertion.AdaptiveSemantics

/-! Coordinate reals read from numeric word-pair filters. Directedness
settles both zero and one bits, and each condition gives a prefix of the real. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.AdaptiveInsertionFilterReals
open FirstOrder SetForcing SetForcing.DenseSuborder AdaptiveInsertionCodedForcing
open CohenInsertion CohenInsertion.AdaptiveResidual Coding

attribute [local instance] sourcePreorder pairPreorder

/-- The actual two finite words of a numeral-coded ambient forcing condition. -/
noncomputable def conditionWords (p : CodedCondition pairSet) : List Bool × List Bool :=
  readWordPair (((numeralConditionEquiv {n | CanonicalWordPairCode n}).symm p).val)

@[simp] theorem conditionWords_numeralConditionEquiv (p : PairCodeCondition) :
    conditionWords (numeralConditionEquiv {n | CanonicalWordPairCode n} p) = readWordPair p.val := by
  simp only [conditionWords,Equiv.symm_apply_apply]

/-- The actual retained forcing order is componentwise prefix, stronger first. -/
theorem conditionWords_le_iff (p q : CodedCondition pairSet) :
    p ≤ q ↔ (conditionWords q).1 <+: (conditionWords p).1 ∧
      (conditionWords q).2 <+: (conditionWords p).2 := Iff.rfl


/-- The actual union of one-bits from a specified coordinate's finite words. -/
def filterWordReal (F : Order.PFilter (CodedCondition pairSet))
    (W : CodedCondition pairSet → List Bool) : Set ℕ :=
  {n | ∃ p ∈ F, n < (W p).length ∧ (W p).getD n false = true}

/-- Directed filters realize every own finite prefix, including prescribed
zero bits. No unboundedness or assumed total-stream object is used here. -/
theorem filterWordReal_prefix
    (F : Order.PFilter (CodedCondition pairSet)) (W : CodedCondition pairSet → List Bool)
    (hW : ∀ p q, p ≤ q → W q <+: W p) (p : CodedCondition pairSet) (hp : p ∈ F) :
    WordPrefix (setReal (filterWordReal F W)) (W p) := by
  classical
  intro n hn
  cases hb : (W p).getD n false with
  | true =>
    have hmem : n ∈ filterWordReal F W := ⟨p,hp,hn,hb⟩
    simp [setReal,hmem]
  | false =>
    have hnot : n ∉ filterWordReal F W := by
      rintro ⟨q,hq,hqn,hqb⟩
      obtain ⟨r,_,hrp,hrq⟩ := F.directed _ hp _ hq
      have hpr := ((wordExtends_iff_prefix _ _).mpr (hW r p hrp)).2 n hn
      have hqr := ((wordExtends_iff_prefix _ _).mpr (hW r q hrq)).2 n hqn
      have hfalse : false = true := hb.symm.trans (hpr.symm.trans (hqr.trans hqb))
      contradiction
    simp [setReal,hnot]

/-- First coordinate: the original odd mask on the source side, and the
actual insertion output on the encoded side. -/
noncomputable def firstReal (F : Order.PFilter (CodedCondition pairSet)) : Set ℕ :=
  filterWordReal F (fun p => (conditionWords p).1)

/-- Second coordinate: original even filler on the source side, adaptive
residual on the encoded side. -/
noncomputable def secondReal (F : Order.PFilter (CodedCondition pairSet)) : Set ℕ :=
  filterWordReal F (fun p => (conditionWords p).2)

theorem firstReal_prefix (F : Order.PFilter (CodedCondition pairSet))
    (p : CodedCondition pairSet) (hp : p ∈ F) :
    WordPrefix (setReal (firstReal F)) (conditionWords p).1 :=
  filterWordReal_prefix F _ (fun p q h => ((conditionWords_le_iff p q).mp h).1) p hp


end TuringJump.Models.AdaptiveInsertionFilterReals
