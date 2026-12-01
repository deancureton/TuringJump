module

public import TuringJump.Models.Native.AutomorphismFormula
public import TuringJump.Coding.Arithmetic.PrefixProgram

/-! Equality of the whole degree graph transports a concrete selected program
back to one map. Prefix absorption keeps the original base and index fixed. -/

@[expose] public section
namespace TuringJump.Models.NativeAutomorphism

/-- Whole graphs identify the image of each common degree, even before their
ideal presentations have been identified. -/
theorem image_eq_of_same_degree_graph
    {I J : Order.Ideal ClassicalDegree} (sigma : I ≃o I) (tau : J ≃o J)
    (H : ZFSet)
    (hSigma : ∀ z, z ∈ H ↔ ∃ a : I,
      ZFSet.pair (SetDegreeObjects.degreeObject a.val)
        (SetDegreeObjects.degreeObject (sigma a).val) = z)
    (hTau : ∀ z, z ∈ H ↔ ∃ b : J,
      ZFSet.pair (SetDegreeObjects.degreeObject b.val)
        (SetDegreeObjects.degreeObject (tau b).val) = z)
    (a : I) (b : J) (hab : a.val = b.val) :
    (sigma a).val = (tau b).val := by
  have hz := (hTau _).mpr ⟨b,rfl⟩
  obtain ⟨c,hc⟩ := (hSigma _).mp hz
  obtain ⟨h0,h1⟩ := ZFSet.pair_inj.mp hc
  have hca : c = a := Subtype.ext ((SetDegreeObjects.degreeObject_injective h0).trans hab.symm)
  rw [hca] at h1
  exact SetDegreeObjects.degreeObject_injective h1

/-- One concrete code absorbs the original source word. The output is the
image under the same chosen map, using actual whole-graph equality rather than
independently selecting a map for each companion. -/
theorem prefixed_program_image_transport
    {I J : Order.Ideal ClassicalDegree} (sigma : I ≃o I) (tau : J ≃o J)
    (H : ZFSet)
    (hSigma : ∀ z, z ∈ H ↔ ∃ a : I,
      ZFSet.pair (SetDegreeObjects.degreeObject a.val)
        (SetDegreeObjects.degreeObject (sigma a).val) = z)
    (hTau : ∀ z, z ∈ H ↔ ∃ b : J,
      ZFSet.pair (SetDegreeObjects.degreeObject b.val)
        (SetDegreeObjects.degreeObject (tau b).val) = z)
    (A Z X : Set ℕ) (word : List Bool) (index : ℕ)
    (hZ : ClassicalDegree.ofSet Z ∈ I)
    (hPre : ClassicalDegree.ofSet (Coding.BinaryGeneric.prependSet word Z) ∈ J)
    (hOutput : ∀ n, characteristic X n ∈ RelativeCode.evalNat
      (oracle (setJoin A (Coding.BinaryGeneric.prependSet word Z))) index n)
    (hImage : ClassicalDegree.ofSet X =
      (tau ⟨ClassicalDegree.ofSet (Coding.BinaryGeneric.prependSet word Z),hPre⟩).val) :
    (∀ n, characteristic X n ∈ RelativeCode.eval (oracle (setJoin A Z))
      (Coding.BinaryGeneric.prependFunctionalCode word (RelativeCode.ofNat index)) n) ∧
    ClassicalDegree.ofSet X = (sigma ⟨ClassicalDegree.ofSet Z,hZ⟩).val := by
  constructor
  · intro n
    rw [Coding.BinaryGeneric.eval_prependFunctionalCode]
    exact hOutput n
  · exact hImage.trans (image_eq_of_same_degree_graph sigma tau H hSigma hTau
      ⟨ClassicalDegree.ofSet Z,hZ⟩
      ⟨ClassicalDegree.ofSet (Coding.BinaryGeneric.prependSet word Z),hPre⟩
      (Coding.BinaryGeneric.ofSet_prependSet word Z).symm).symm

end TuringJump.Models.NativeAutomorphism
