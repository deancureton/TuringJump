module

public import TuringJump.OrderLanguage.TypedAssignmentFormula
public import TuringJump.OrderLanguage.AssignmentNativeOrderIso
public import TuringJump.Coding.Membership.OmegaEnumerationUniqueness

/-! Actual native and range ideals of every accepted finite assignment code. -/

@[expose] public section
namespace TuringJump.OrderLanguage
open FirstOrder FirstOrder.Language Models Coding Coding.MembershipSyntax

/-- An arbitrary accepted assignment constructs its original standard membership
model, actual jump-closed native ideal, actual range ideal, and original graph
isomorphism. External well-foundedness and native/range equality are not assumed. -/
theorem typedAssignmentFormula_constructs_nativeSemantics
    (d : RelationCode 1) (s : RelationCode 2) (a m : RelationCode 3)
    (z : ClassicalDegree) (R S F : RelationCode 2) (V I : RelationCode 1)
    (G : RelationCode 2) (E : ℕ ≃ DecodedDomain d)
    (hz : (E 0).val = z)
    (hs : ∀ i j, decodedBinary s (E i).val (E j).val ↔ j = i+1)
    (ha : ∀ i j k, decodedTernary a (E i).val (E j).val (E k).val ↔ k = i+j)
    (hm : ∀ i j k, decodedTernary m (E i).val (E j).val (E k).val ↔ k = i*j)
    (hTyped : (typedAssignmentFormula d s a m z R S F V I G).Realize id) :
    let r := fun i j => decodedBinary R (E i).val (E j).val
    letI := natMembershipStructure r
    ∃ ω z' A M f, StandardOmegaWitness r ω z' f ∧
      (∀ n u, decodedBinary F (E n).val (E u).val ↔ f n = u) ∧
      (ℕ ⊨ membershipTheory) ∧
      (∀ x y, (∀ u, r u x ↔ r u y) → x = y) ∧
      (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize ![ω,z',A,M] ∧
      ∃ N J : Order.Ideal ClassicalDegree,
        (N : Set ClassicalDegree) = AbstractDegree.degreeImage r ω f ∧
        (J : Set ClassicalDegree) = {y | decodedUnary I y} ∧
        (N : Set ClassicalDegree).Countable ∧
        (∀ x ∈ N, ClassicalDegree.jump x ∈ N) ∧
        ∃ rho : N ≃o J, ∀ x : AbstractDegree.Real r ω,
          ∀ hx : AbstractDegree.nativeDegree r f x ∈ N, ∀ y,
            decodedBinary G (E x.val).val y ↔
              (rho ⟨AbstractDegree.nativeDegree r f x,hx⟩).val = y := by
  let r := fun i j => decodedBinary R (E i).val (E j).val
  let := natMembershipStructure r
  have hr : ∀ b : Fin 2 → ℕ,
      Structure.RelMap (L := membershipLanguage) orderRel.le b ↔ r (b 0) (b 1) :=
    fun _ => Iff.rfl
  obtain ⟨hCode,hIdeal,hAssignment⟩ :=
    (show (arithmeticModelFormula d s a m z R S F V).Realize id ∧
      (idealCodeFormula I).Realize id ∧ (assignmentFormula d R I G).Realize id from
      (Formula.realize_inf.mp hTyped).imp_right Formula.realize_inf.mp)
  have hsem := (realize_arithmeticModelFormula d s a m z R S F V id E hz hs ha hm).mp hCode
  have hNumeric := (realize_arithmeticModelNumeric r hr
    (fun n => n ∈ computationTrace V E) (fun i j => decodedBinary S (E i).val (E j).val)
    (fun i j => decodedBinary F (E i).val (E j).val)).mpr (by
      simpa only [Set.ext_iff, funext_iff, eq_iff_iff, Set.mem_ofPred_eq,
        Function.id_comp, r] using hsem)
  obtain ⟨ω,z',A,M,f,hStd,hLiteral⟩ := arithmeticModelNumeric_witnesses r hr
    (fun n => n ∈ computationTrace V E) (fun i j => decodedBinary S (E i).val (E j).val)
    (fun i j => decodedBinary F (E i).val (E j).val) hNumeric
  have hmodel : ℕ ⊨ membershipTheory := hsem.2.2.1
  have htheory := hmodel
  rw [Theory.model_iff] at htheory
  have hExt := AbstractMembershipPairs.extensionality_of_sentence hr
    (htheory _ (Or.inr ⟨.extensionality,rfl⟩))
  let N : Order.Ideal ClassicalDegree := {
    carrier := AbstractDegree.degreeImage r ω f
    lower' := AbstractDegree.degreeImage_isLowerSet r hr hmodel ω z' A M hStd hExt hLiteral
    nonempty' := AbstractDegree.degreeImage_nonempty r ω f
    directed' := by
      intro x hx y hy
      exact ⟨x ⊔ y,AbstractDegree.degreeImage_sup_closed r hr hmodel ω z' A M
        hStd hExt hLiteral x hx y hy,le_sup_left,le_sup_right⟩ }
  have hDI := (realize_idealCodeFormula I id).mp hIdeal
  let J : Order.Ideal ClassicalDegree := {
    carrier := {y | decodedUnary I y}
    lower' := fun _ _ hxy hy => hDI.2.1 _ _ hxy hy
    nonempty' := hDI.1
    directed' := fun x hx y hy => hDI.2.2 x y hx hy }
  have hgraph := hsem.2.2.2.1
  rw [hsem.2.1] at hgraph
  have hf := hgraph.graph_iff_of_standardOmegaWitness r hr hExt hStd
  refine ⟨ω,z',A,M,f,hStd,hf,hmodel,hExt,hLiteral,N,J,rfl,rfl,
    AbstractDegree.degreeImage_countable r ω f,?_,?_⟩
  · exact AbstractDegree.degreeImage_jump_closed r hr hmodel ω z' A M hStd hExt hLiteral
  · exact assignmentFormula_constructs_nativeOrderIso r hr hmodel hStd hExt hLiteral
      d R E (fun _ _ => Iff.rfl) I G N J rfl rfl hAssignment

end TuringJump.OrderLanguage
