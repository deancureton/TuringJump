module

public import TuringJump.Models.Abstract.DegreeInterpretation
public import TuringJump.Coding.Relations.TraceRealization

/-! # Actual finite codes for the canonical native assignment

The enumeration of the original domain is retained. Coding is exact on every
ambient tuple, including tuples outside that domain or the native image.
-/

@[expose] public section
namespace TuringJump.Coding
open Models

/-- The canonical assignment uses precisely the original model traces. -/
def nativeAssignmentGraph (R : ℕ → ℕ → Prop) (ω : ℕ) (f : ℕ → ℕ)
    (d : RelationCode 1) (E : ℕ ≃ DecodedDomain d) (x y : ClassicalDegree) : Prop :=
  ∃ n, modelReal R ω n ∧ x = (E n).val ∧
    y = ClassicalDegree.ofSet (modelTrace R f n)

/-- Actual graph parameters on the same domain, with no new naming scheme. -/
theorem exists_nativeAssignmentGraph_code (R : ℕ → ℕ → Prop) (ω : ℕ) (f : ℕ → ℕ)
    (d : RelationCode 1) (E : ℕ ≃ DecodedDomain d) :
    ∃ G : RelationCode 2, ∀ x y, decodedBinary G x y ↔
      nativeAssignmentGraph R ω f d E x y := by
  let tuple (n : ℕ) : Fin 2 → ClassicalDegree :=
    ![(E n).val, ClassicalDegree.ofSet (modelTrace R f n)]
  let relation : Set (Fin 2 → ClassicalDegree) := tuple '' {n | modelReal R ω n}
  obtain ⟨G,hG⟩ := exists_relation_formula_parameters 2 relation
    ((Set.to_countable {n | modelReal R ω n}).image tuple)
  refine ⟨G,fun x y => ?_⟩
  rw [decodedBinary, decodedRelation, hG]
  constructor
  · rintro ⟨n,hn,he⟩
    exact ⟨n,hn,(congrFun he 0).symm,(congrFun he 1).symm⟩
  · rintro ⟨n,hn,hx,hy⟩
    refine ⟨n,hn,?_⟩
    funext i
    fin_cases i
    · exact hx.symm
    · exact hy.symm

/-- Actual unary parameters for the entire native degree image. -/
theorem exists_nativeDegreeImage_code (R : ℕ → ℕ → Prop) (ω : ℕ) (f : ℕ → ℕ) :
    ∃ I : RelationCode 1, ∀ y, decodedUnary I y ↔
      y ∈ AbstractDegree.degreeImage R ω f :=
  exists_unary_code _ (AbstractDegree.degreeImage_countable R ω f)


end TuringJump.Coding
