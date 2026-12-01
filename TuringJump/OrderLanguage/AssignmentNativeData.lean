module

public import TuringJump.OrderLanguage.AssignmentAlternationFormula
public import TuringJump.OrderLanguage.TypedAssignmentNativeSemantics
public import TuringJump.OrderLanguage.AssignmentNativeExtension

/-! Constructed native data for arbitrary finite assignment bundles. -/
@[expose] public section
namespace TuringJump.OrderLanguage
open FirstOrder FirstOrder.Language Models Coding Coding.MembershipSyntax

abbrev assignmentRelation (d : RelationCode 1) (E : ℕ ≃ DecodedDomain d)
    (b : AssignmentBundle → ClassicalDegree) : ℕ → ℕ → Prop :=
  fun i j => decodedBinary (assignmentBinary b 0) (E i).val (E j).val

/-- These data describe the original model and its actual native map. The
constructor below derives every field from the finite assignment formula. -/
structure NativeAssignmentData (d : RelationCode 1) (E : ℕ ≃ DecodedDomain d)
    (b : AssignmentBundle → ClassicalDegree) where
  omega : ℕ
  zero : ℕ
  add : ℕ
  mul : ℕ
  numeral : ℕ → ℕ
  standard : letI := natMembershipStructure (assignmentRelation d E b)
    StandardOmegaWitness (assignmentRelation d E b) omega zero numeral
  numeral_graph : ∀ n u, decodedBinary (assignmentBinary b 2) (E n).val (E u).val ↔ numeral n = u
  theory : letI := natMembershipStructure (assignmentRelation d E b); ℕ ⊨ membershipTheory
  extensional : ∀ x y, (∀ u, assignmentRelation d E b u x ↔ assignmentRelation d E b u y) → x = y
  arithmetic : letI := natMembershipStructure (assignmentRelation d E b)
    (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize ![omega,zero,add,mul]
  native : Order.Ideal ClassicalDegree
  range : Order.Ideal ClassicalDegree
  native_coe : (native : Set ClassicalDegree) = AbstractDegree.degreeImage
    (assignmentRelation d E b) omega numeral
  range_coe : (range : Set ClassicalDegree) = {y | decodedUnary (assignmentUnary b 1) y}
  native_countable : (native : Set ClassicalDegree).Countable
  native_jump : ∀ x ∈ native, ClassicalDegree.jump x ∈ native
  toRange : native ≃o range
  graph : ∀ x : AbstractDegree.Real (assignmentRelation d E b) omega,
    ∀ hx : AbstractDegree.nativeDegree (assignmentRelation d E b) numeral x ∈ native, ∀ y,
      decodedBinary (assignmentBinary b 3) (E x.val).val y ↔
        (toRange ⟨AbstractDegree.nativeDegree (assignmentRelation d E b) numeral x,hx⟩).val = y

/-- No model correctness or native-map existence hypotheses are added. -/
theorem exists_nativeAssignmentData
    (d : RelationCode 1) (s : RelationCode 2) (a m : RelationCode 3)
    (z : ClassicalDegree) (E : ℕ ≃ DecodedDomain d)
    (hz : (E 0).val = z)
    (hs : ∀ i j, decodedBinary s (E i).val (E j).val ↔ j = i+1)
    (ha : ∀ i j k, decodedTernary a (E i).val (E j).val (E k).val ↔ k = i+j)
    (hm : ∀ i j k, decodedTernary m (E i).val (E j).val (E k).val ↔ k = i*j)
    (b : AssignmentBundle → ClassicalDegree)
    (hTyped : (bundledAssignmentFormula d s a m z b).Realize id) :
    Nonempty (NativeAssignmentData d E b) := by
  obtain ⟨ω,z',A,M,f,hStd,hf,hmodel,hExt,hLiteral,N,J,hN,hJ,hcount,hJump,rho,hG⟩ :=
    typedAssignmentFormula_constructs_nativeSemantics d s a m z
      (assignmentBinary b 0) (assignmentBinary b 1) (assignmentBinary b 2)
      (assignmentUnary b 0) (assignmentUnary b 1) (assignmentBinary b 3)
      E hz hs ha hm hTyped
  exact ⟨⟨ω,z',A,M,f,hStd,hf,hmodel,hExt,hLiteral,N,J,hN,hJ,hcount,hJump,rho,hG⟩⟩

/-- The original finite extension test forces actual native inclusion and
agreement, for any constructed data witnessing each original assignment. -/
theorem NativeAssignmentData.agreement_of_extension
    {d : RelationCode 1} (s : RelationCode 2) (a m : RelationCode 3)
    (z : ClassicalDegree) {E : ℕ ≃ DecodedDomain d}
    (hz : (E 0).val = z)
    (hs : ∀ i j, decodedBinary s (E i).val (E j).val ↔ j = i+1)
    (ha : ∀ i j k, decodedTernary a (E i).val (E j).val (E k).val ↔ k = i+j)
    (hm : ∀ i j k, decodedTernary m (E i).val (E j).val (E k).val ↔ k = i*j)
    {b c : AssignmentBundle → ClassicalDegree}
    (B : NativeAssignmentData d E b) (C : NativeAssignmentData d E c)
    (hExt : (bundledAssignmentExtensionFormula d s a m z b c).Realize id) :
    ∃ hBC : (B.native : Set ClassicalDegree) ⊆ C.native,
      ∀ x : B.native, (C.toRange ⟨x.val,hBC x.property⟩).val = (B.toRange x).val := by
  exact assignmentExtensionFormula_nativeAgreement d s a m z E hz hs ha hm
    (assignmentBinary b 0) (assignmentBinary b 2) (assignmentBinary c 0) (assignmentBinary c 2)
    B.omega B.zero C.omega C.zero B.numeral C.numeral B.standard C.standard
    B.extensional C.extensional B.numeral_graph C.numeral_graph
    (assignmentUnary b 1) (assignmentUnary c 1) (assignmentBinary b 3) (assignmentBinary c 3)
    B.native C.native B.range C.range B.native_coe C.native_coe
    B.toRange C.toRange B.graph C.graph hExt

end TuringJump.OrderLanguage
