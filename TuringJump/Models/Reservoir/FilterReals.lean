module

public import TuringJump.Models.Reservoir.CodedForcing
public import TuringJump.Models.Insertion.AdaptiveInsertionFilterReals

/-! Coordinate reals for separate-reservoir forcing. Finite words are read
from the triple condition code, and directedness gives each coordinate real
the corresponding prefixes. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.ReservoirFilterReals
open FirstOrder SetForcing SetForcing.DenseSuborder ReservoirCodedForcing
open AdaptiveInsertionCodedForcing (pairSet numeralConditionEquiv)
open CohenInsertion CohenInsertion.Reservoir
open CohenInsertion.AdaptiveResidual (encode Legal encode_output_projections)
open Coding

attribute [local instance] ReservoirCodedForcing.triplePreorder
  ReservoirCodedForcing.sourcePreorder AdaptiveInsertionCodedForcing.pairPreorder

/-- The original mask, filler and independent spare words, in this order. -/
noncomputable def sourceWords (p : CodedCondition tripleSet) : WordTriple :=
  readSourceTriple ((numeralConditionEquiv {n | CanonicalTripleCode n}).symm p).val

@[simp] theorem sourceWords_numeralConditionEquiv (p : TripleCodeCondition) :
    sourceWords (numeralConditionEquiv {n | CanonicalTripleCode n} p) = readSourceTriple p.val := by
  simp only [sourceWords,Equiv.symm_apply_apply]

theorem sourceWords_le_iff (p q : CodedCondition tripleSet) :
    p ≤ q ↔ (sourceWords q).1.1 <+: (sourceWords p).1.1 ∧
      (sourceWords q).1.2 <+: (sourceWords p).1.2 ∧
      (sourceWords q).2 <+: (sourceWords p).2 := Iff.rfl


/-- Union of the actual assigned one-bits of one source coordinate. -/
def coordinateReal (F : Order.PFilter (CodedCondition tripleSet))
    (W : CodedCondition tripleSet → List Bool) : Set ℕ :=
  {n | ∃ p ∈ F, n < (W p).length ∧ (W p).getD n false = true}

/-- Directedness identifies every prescribed source bit, including zero. -/
theorem coordinateReal_prefix (F : Order.PFilter (CodedCondition tripleSet))
    (W : CodedCondition tripleSet → List Bool)
    (hW : ∀ p q, p ≤ q → W q <+: W p) (p : CodedCondition tripleSet) (hp : p ∈ F) :
    WordPrefix (setReal (coordinateReal F W)) (W p) := by
  classical
  intro n hn
  cases hb : (W p).getD n false with
  | true =>
    have hmem : n ∈ coordinateReal F W := ⟨p,hp,hn,hb⟩
    simp [setReal,hmem]
  | false =>
    have hnot : n ∉ coordinateReal F W := by
      rintro ⟨q,hq,hqn,hqb⟩
      obtain ⟨r,_,hrp,hrq⟩ := F.directed _ hp _ hq
      have hpr := ((wordExtends_iff_prefix _ _).mpr (hW r p hrp)).2 n hn
      have hqr := ((wordExtends_iff_prefix _ _).mpr (hW r q hrq)).2 n hqn
      have hfalse : false = true := hb.symm.trans (hpr.symm.trans (hqr.trans hqb))
      contradiction
    simp [setReal,hnot]

noncomputable def maskReal (F : Order.PFilter (CodedCondition tripleSet)) : Set ℕ :=
  coordinateReal F (fun p => (sourceWords p).1.1)

noncomputable def fillerReal (F : Order.PFilter (CodedCondition tripleSet)) : Set ℕ :=
  coordinateReal F (fun p => (sourceWords p).1.2)

noncomputable def spareReal (F : Order.PFilter (CodedCondition tripleSet)) : Set ℕ :=
  coordinateReal F (fun p => (sourceWords p).2)

theorem maskReal_prefix (F : Order.PFilter (CodedCondition tripleSet))
    (p : CodedCondition tripleSet) (hp : p ∈ F) :
    WordPrefix (setReal (maskReal F)) (sourceWords p).1.1 :=
  coordinateReal_prefix F _ (fun p q h => ((sourceWords_le_iff p q).mp h).1) p hp

theorem fillerReal_prefix (F : Order.PFilter (CodedCondition tripleSet))
    (p : CodedCondition tripleSet) (hp : p ∈ F) :
    WordPrefix (setReal (fillerReal F)) (sourceWords p).1.2 :=
  coordinateReal_prefix F _ (fun p q h => ((sourceWords_le_iff p q).mp h).2.1) p hp

theorem spareReal_prefix (F : Order.PFilter (CodedCondition tripleSet))
    (p : CodedCondition tripleSet) (hp : p ∈ F) :
    WordPrefix (setReal (spareReal F)) (sourceWords p).2 :=
  coordinateReal_prefix F _ (fun p q h => ((sourceWords_le_iff p q).mp h).2.2) p hp


end TuringJump.Models.ReservoirFilterReals
