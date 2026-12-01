module

public import TuringJump.OrderLanguage.TypedAssignmentFormula
public import TuringJump.Coding.Membership.OmegaEnumerationUniqueness

/-! # Typed assignment codes retain the original standard omega graph -/

@[expose] public section
namespace TuringJump.OrderLanguage
open FirstOrder FirstOrder.Language Models Coding Coding.MembershipSyntax

/-- Actual typed assignment codes preserve the original membership relation,
standard omega enumeration, native degree image, and native assignment graph. -/
theorem exists_typedAssignment_codes_with_graph
    (relation : ℕ → ℕ → Prop)
    (hmodel : letI := natMembershipStructure relation; ℕ ⊨ membershipTheory) {ω z' A M : ℕ} {f : ℕ → ℕ}
    (h : letI := natMembershipStructure relation; StandardOmegaWitness relation ω z' f)
    (hExt : ∀ x y, (∀ u, relation u x ↔ relation u y) → x = y)
    (hLiteral : letI := natMembershipStructure relation;
      (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize ![ω,z',A,M])
    (d : RelationCode 1) (s : RelationCode 2) (a m : RelationCode 3)
    (z : ClassicalDegree) (E : ℕ ≃ DecodedDomain d)
    (hz : (E 0).val = z)
    (hs : ∀ i j, decodedBinary s (E i).val (E j).val ↔ j = i+1)
    (ha : ∀ i j k, decodedTernary a (E i).val (E j).val (E k).val ↔ k = i+j)
    (hm : ∀ i j k, decodedTernary m (E i).val (E j).val (E k).val ↔ k = i*j) :
    ∃ R S F : RelationCode 2, ∃ V I : RelationCode 1, ∃ G : RelationCode 2,
      (∀ i j, decodedBinary R (E i).val (E j).val ↔ relation i j) ∧
      (∀ n u, decodedBinary F (E n).val (E u).val ↔ f n = u) ∧
      (∀ y, decodedUnary I y ↔ y ∈ AbstractDegree.degreeImage relation ω f) ∧
      (∀ x y, decodedBinary G x y ↔ nativeAssignmentGraph relation ω f d E x y) ∧
      (typedAssignmentFormula d s a m z R S F V I G).Realize id := by
  let := natMembershipStructure relation
  have hR : ∀ b : Fin 2 → ℕ,
      Structure.RelMap (L := membershipLanguage) orderRel.le b ↔ relation (b 0) (b 1) :=
    fun _ => Iff.rfl
  obtain ⟨R,S,F,V,I,G,hr,hI,hG,hTyped⟩ :=
    exists_typedAssignment_codes relation hmodel h hExt hLiteral d s a m z E hz hs ha hm
  have hArithmetic : (arithmeticModelFormula d s a m z R S F V).Realize id :=
    (Formula.realize_inf.mp hTyped).1
  have hc := (realize_arithmeticModelFormula d s a m z R S F V id E hz hs ha hm).mp
    hArithmetic
  have heR : (fun n u => decodedBinary R (E n).val (E u).val) = relation := by
    funext n u
    exact propext (hr n u)
  have hOmega : OmegaGraphCondition relation (Sat relation)
      (fun n u => decodedBinary F (E n).val (E u).val) := by
    have ht := hc.2.1
    have hg := hc.2.2.2.1
    rw [ht] at hg
    simpa only [Function.id_comp, heR] using hg
  exact ⟨R,S,F,V,I,G,hr,
    hOmega.graph_iff_of_standardOmegaWitness relation hR hExt h,hI,hG,hTyped⟩

end TuringJump.OrderLanguage
