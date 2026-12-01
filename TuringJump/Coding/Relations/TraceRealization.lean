module

public import TuringJump.Coding.Arithmetic.ComputationOperations

/-! Finite relation codes realizing unary predicates and binary relations on a fixed standard coded domain. -/

@[expose] public section

namespace TuringJump.Coding

theorem exists_computationTrace_code (domain : RelationCode 1)
    (E : ℕ ≃ DecodedDomain domain) (X : Set ℕ) :
    ∃ p : RelationCode 1, computationTrace p E = X := by
  let S : Set ClassicalDegree := (fun n => (E n).1) '' X
  obtain ⟨p,hp⟩ := exists_unary_code S ((Set.to_countable X).image _)
  refine ⟨p,?_⟩
  ext n
  change decodedUnary p (E n).1 ↔ n ∈ X
  rw [hp]
  constructor
  · rintro ⟨m,hm,he⟩
    have hmn : m = n := E.injective (Subtype.ext he)
    exact hmn ▸ hm
  · intro hn
    exact ⟨n,hn,rfl⟩

end TuringJump.Coding

namespace TuringJump.Coding

/-- Every original binary Nat relation has an actual finite code on any fixed standard domain; no
pre-existing truth or relation code is assumed. -/
theorem exists_binary_trace_code (domain : RelationCode 1)
    (E : ℕ ≃ DecodedDomain domain) (R : ℕ → ℕ → Prop) :
    ∃ p : RelationCode 2, ∀ n m, decodedBinary p (E n).1 (E m).1 ↔ R n m := by
  let pairs : Set (ℕ × ℕ) := {p | R p.1 p.2}
  let codeTuple (p : ℕ × ℕ) : Fin 2 → ClassicalDegree := ![(E p.1).1,(E p.2).1]
  let relation : Set (Fin 2 → ClassicalDegree) := codeTuple '' pairs
  obtain ⟨p,hp⟩ := exists_relation_formula_parameters 2 relation ((Set.to_countable pairs).image _)
  refine ⟨p,?_⟩
  intro n m
  rw [decodedBinary,decodedRelation,hp]
  constructor
  · rintro ⟨⟨i,j⟩,hij,he⟩
    have hin : i = n := E.injective (Subtype.ext (by simpa [codeTuple] using congrFun he 0))
    have hjm : j = m := E.injective (Subtype.ext (by simpa [codeTuple] using congrFun he 1))
    exact hin ▸ hjm ▸ hij
  · intro hnm
    refine ⟨(n,m),hnm,?_⟩
    funext i
    fin_cases i <;> rfl

end TuringJump.Coding
