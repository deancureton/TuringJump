module

public import TuringJump.Coding.Primitive.Equations
public import TuringJump.Coding.Standard.Arithmetic
public import TuringJump.Coding.Relations.Decoding

/-! # Actual finite graph codes for primitive computation assignments

The number of graph slots is finite and depends only on the program syntax.
No bound on the degrees of these graph codes is asserted.
-/

@[expose] public section

namespace TuringJump.Coding.PrimitiveCode

open ClassicalDegree OrderLanguage


/-- Graph realization is available on every injective countable presentation,
including any presentation constructed by the arithmetic recognizer. -/
theorem exists_functionGraphCode_on (E : ℕ → ClassicalDegree)
    (hE : Function.Injective E) (f : ℕ → ℕ) :
    ∃ p : RelationCode 2, ∀ m n,
      decodedBinary p (E m) (E n) ↔ n = f m := by
  let R : Set (Fin 2 → ClassicalDegree) :=
    Set.range (fun m : ℕ => ![E m,E (f m)])
  obtain ⟨p,hp⟩ := exists_relation_formula_parameters 2 R
    (Set.countable_range _)
  refine ⟨p,?_⟩
  intro m n
  have hv : (fun i : Fin 2 => if i = 0 then E m else E n) = ![E m,E n] := by
    funext i
    fin_cases i <;> rfl
  change (relationFormula 2).Realize
    (Sum.elim (fun i : Fin 2 => if i = 0 then E m else E n) p) ↔ _
  rw [hv,hp]
  constructor
  · rintro ⟨k,hk⟩
    have hk0 : k = m := hE (congrFun hk 0)
    have hk1 : f k = n := hE (congrFun hk 1)
    exact hk1.symm.trans (congrArg f hk0)
  · intro h
    exact ⟨m,by subst n; rfl⟩


end TuringJump.Coding.PrimitiveCode
