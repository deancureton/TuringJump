module

public import TuringJump.OrderLanguage.ArithmeticModelFormula
public import TuringJump.OrderLanguage.CanonicalAssignment
public import TuringJump.OrderLanguage.IdealFormula

/-! # Finite assignment type with actual model and ideal realizations -/

@[expose] public section
namespace TuringJump.OrderLanguage
open FirstOrder FirstOrder.Language Models Coding Coding.MembershipSyntax

/-- The range is explicitly an ambient degree ideal, in addition to the local
quotient-map conditions. The model type includes realized standard arithmetic. -/
noncomputable def typedAssignmentFormula {α : Type}
    (d : RelationParams 1 → α) (s : RelationParams 2 → α)
    (a m : RelationParams 3 → α) (z : α)
    (R S F : RelationParams 2 → α) (V I : RelationParams 1 → α)
    (G : RelationParams 2 → α) : Language.order.Formula α :=
  arithmeticModelFormula d s a m z R S F V ⊓
    (idealCodeFormula I ⊓ assignmentFormula d R I G)

/-- Every original standard full membership model has actual finite codes for its complete
assignment type and its same native degree image. -/
theorem exists_typedAssignment_codes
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
      (∀ y, decodedUnary I y ↔ y ∈ AbstractDegree.degreeImage relation ω f) ∧
      (∀ x y, decodedBinary G x y ↔ nativeAssignmentGraph relation ω f d E x y) ∧
      (typedAssignmentFormula d s a m z R S F V I G).Realize id := by
  let := natMembershipStructure relation
  have hR : ∀ b : Fin 2 → ℕ, Structure.RelMap (L := membershipLanguage) orderRel.le b ↔ relation (b 0) (b 1) :=
    fun _ => Iff.rfl
  obtain ⟨R,S,F,V,hr,hcode⟩ := exists_arithmeticModel_codes d s a m z E hz hs ha hm
    relation (fun n u => f n = u)
    (by exact hmodel) (h.realizes_graph relation hR)
    ((arithmeticExistenceFormula_iff relation hR).mpr ⟨ω,z',A,M,hLiteral⟩)
  obtain ⟨I,G,hI,hG,hassignment⟩ := exists_canonicalAssignment relation hR hmodel h hExt hLiteral d R E hr
  have hideal : DegreeIdeal (decodedUnary I) := by
    apply DegreeIdeal.of_lower_sup_closed
    · obtain ⟨x,hx⟩ := AbstractDegree.degreeImage_nonempty relation ω f
      exact ⟨x,(hI x).mpr hx⟩
    · intro x y hxy hy
      exact (hI x).mpr (AbstractDegree.degreeImage_isLowerSet relation hR hmodel ω z' A M h hExt hLiteral
        hxy ((hI y).mp hy))
    · intro x y hx hy
      exact (hI _).mpr (AbstractDegree.degreeImage_sup_closed relation hR hmodel ω z' A M h hExt hLiteral
        x ((hI x).mp hx) y ((hI y).mp hy))
  exact ⟨R,S,F,V,I,G,hr,hI,hG,Formula.realize_inf.mpr
    ⟨hcode,Formula.realize_inf.mpr ⟨(realize_idealCodeFormula I id).mpr hideal,hassignment⟩⟩⟩

end TuringJump.OrderLanguage
