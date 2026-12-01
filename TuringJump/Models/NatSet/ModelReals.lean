module

public import TuringJump.Models.NatSet.Model
public import TuringJump.Models.Abstract.ArithmeticClosure

/-! Exact original real objects and traces for Nat presentations of transitive sets. -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language

/-- Actual elements of N that are subsets of the original omega. -/
def NatSetInternalReal (N : ZFSet) :=
  {x : membershipSetStructure N // x.val.value ⊆ omega.value}

def natSetRealTrace {N : ZFSet} (x : NatSetInternalReal N) : Set ℕ :=
  setTrace x.val.val.value

/-- Restricted subset recognition is exact because all members of each object
are in the transitive carrier. No correctness assumption on traces is used. -/
theorem natSet_modelReal_iff {N : ZFSet} (e : ℕ ≃ membershipSetStructure N)
    (hN : N.IsTransitive) (hw : omega.value ∈ N) (i : ℕ) :
    modelReal (natSetRelation e) (natSetOmegaIndex e hw) i ↔
      (e i).val.value ⊆ omega.value := by
  change (∀ u, natSetRelation e u i → natSetRelation e u (natSetOmegaIndex e hw)) ↔ _
  simp only [natSetRelation,natSetEnumeration_omegaIndex]
  constructor
  · intro h x hx
    let y : membershipSetStructure N := ⟨⟨x⟩,hN _ (e i).property hx⟩
    simpa only [e.apply_symm_apply] using h (e.symm y) (by simpa only [e.apply_symm_apply] using hx)
  · exact fun h u hu => h hu

/-- Exact equality holds even for indices that are not real objects. -/
theorem natSet_modelTrace_eq_setTrace {N : ZFSet} (e : ℕ ≃ membershipSetStructure N)
    (hN : N.IsTransitive) (hw : omega.value ∈ N) (i : ℕ) :
    modelTrace (natSetRelation e) (natSetNumeralIndex e hN hw) i =
      setTrace (e i).val.value := by
  ext n
  simp only [modelTrace,setTrace,Set.mem_ofPred_eq,natSetRelation,natSetEnumeration_numeralIndex]

/-- The actual original real objects are equivalent to the modelReal objects
in this very enumeration, rather than merely sharing some traces. -/
noncomputable def natSetRealEquiv {N : ZFSet} (e : ℕ ≃ membershipSetStructure N)
    (hN : N.IsTransitive) (hw : omega.value ∈ N) :
    NatSetInternalReal N ≃ {i : ℕ // modelReal (natSetRelation e) (natSetOmegaIndex e hw) i} where
  toFun x := ⟨e.symm x.val,(natSet_modelReal_iff e hN hw _).mpr (by simpa using x.property)⟩
  invFun i := ⟨e i.val,(natSet_modelReal_iff e hN hw _).mp i.property⟩
  left_inv x := by apply Subtype.ext; exact e.apply_symm_apply _
  right_inv i := by apply Subtype.ext; exact e.symm_apply_apply _

@[simp] theorem natSetRealEquiv_trace {N : ZFSet} (e : ℕ ≃ membershipSetStructure N)
    (hN : N.IsTransitive) (hw : omega.value ∈ N) (x : NatSetInternalReal N) :
    modelTrace (natSetRelation e) (natSetNumeralIndex e hN hw)
      (natSetRealEquiv e hN hw x).val = natSetRealTrace x := by
  rw [natSet_modelTrace_eq_setTrace]
  exact congrArg (fun y : membershipSetStructure N => setTrace y.val.value) (e.apply_symm_apply x.val)


/-- Original real parameters belong to N exactly when the same real is a
modelReal trace in the Nat presentation. -/
theorem natSet_realSet_mem_iff {N : ZFSet} (e : ℕ ≃ membershipSetStructure N)
    (hN : N.IsTransitive) (hw : omega.value ∈ N) (X : Set ℕ) :
    realSet X ∈ N ↔ ∃ i, modelReal (natSetRelation e) (natSetOmegaIndex e hw) i ∧
      modelTrace (natSetRelation e) (natSetNumeralIndex e hN hw) i = X := by
  constructor
  · intro hx
    let x : NatSetInternalReal N := ⟨⟨⟨realSet X⟩,hx⟩,realSet_subset_omega X⟩
    refine ⟨(natSetRealEquiv e hN hw x).val,(natSetRealEquiv e hN hw x).property,?_⟩
    rw [natSetRealEquiv_trace]
    exact setTrace_realSet X
  · rintro ⟨i,hi,ht⟩
    rw [natSet_modelTrace_eq_setTrace] at ht
    have he := realSet_setTrace (e i).val.value ((natSet_modelReal_iff e hN hw i).mp hi)
    rw [ht] at he
    exact he ▸ (e i).property


end TuringJump.Models
