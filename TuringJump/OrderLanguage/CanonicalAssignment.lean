module

public import TuringJump.OrderLanguage.AssignmentFormula
public import TuringJump.Coding.Native.AssignmentGraph

/-! # Actual canonical realizations of the finite local assignment formula -/

@[expose] public section
namespace TuringJump.OrderLanguage
open FirstOrder FirstOrder.Language Models Coding Coding.MembershipSyntax

section
variable [membershipLanguage.Structure ℕ] (R : ℕ → ℕ → Prop)
    (hR : ∀ a : Fin 2 → ℕ, Structure.RelMap (L := membershipLanguage) orderRel.le a ↔ R (a 0) (a 1))
    (hmodel : ℕ ⊨ membershipTheory) {ω z A M : ℕ} {f : ℕ → ℕ}
    (h : StandardOmegaWitness R ω z f)
    (hExt : ∀ a b, (∀ u, R u a ↔ R u b) → a = b)
    (hLiteral : (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize ![ω,z,A,M])
    (d : RelationCode 1) (r : RelationCode 2) (E : ℕ ≃ DecodedDomain d)
    (hr : ∀ i j, decodedBinary r (E i).val (E j).val ↔ R i j)
include hR hmodel h hExt hLiteral hr

-- The structure parameter ranges over arbitrary interpretations on ℕ.
set_option linter.concreteInstances false in
/-- Actual original native degrees form the range of one constructed local assignment, using the
same model names and enumeration throughout. -/
theorem exists_canonicalAssignment :
    ∃ I : RelationCode 1, ∃ G : RelationCode 2,
      (∀ y, decodedUnary I y ↔ y ∈ AbstractDegree.degreeImage R ω f) ∧
      (∀ x y, decodedBinary G x y ↔ nativeAssignmentGraph R ω f d E x y) ∧
      (assignmentFormula d r I G).Realize id := by
  obtain ⟨I,hI⟩ := exists_nativeDegreeImage_code R ω f
  obtain ⟨G,hG⟩ := exists_nativeAssignmentGraph_code R ω f d E
  refine ⟨I,G,hI,hG,realize_assignmentFormula d r I G |>.mpr ?_⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro x y hxy
    obtain ⟨i,hi,rfl,rfl⟩ := (hG x y).mp hxy
    exact ⟨(realize_interpretedRealFormula_numeral R hR d r E hr h hExt i).mpr hi,
      (hI _).mpr ⟨⟨i,hi⟩,rfl⟩⟩
  · intro x hx
    obtain ⟨i,rfl,hi⟩ := (realize_interpretedRealFormula R hR d r E hr h hExt x).mp hx
    exact ⟨ClassicalDegree.ofSet (modelTrace R f i),(hG _ _).mpr ⟨i,hi,rfl,rfl⟩⟩
  · intro y hy
    obtain ⟨i,rfl⟩ := (hI y).mp hy
    exact ⟨(E i.val).val,(hG _ _).mpr ⟨i.val,i.property,rfl,rfl⟩⟩
  · intro x x' y y' hxy hx'y'
    obtain ⟨i,_,rfl,rfl⟩ := (hG x y).mp hxy
    obtain ⟨j,_,rfl,rfl⟩ := (hG x' y').mp hx'y'
    exact (realize_interpretedReductionFormula_numeral R hR d r E hr h hExt
      hmodel hLiteral i j).symm

end
end TuringJump.OrderLanguage
